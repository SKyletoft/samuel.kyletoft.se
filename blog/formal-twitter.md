# My Adventures In Formal Specification - Writing the Spec

Samuel Kyletoft -- [samuel@kyletoft.se](mailto:samuel@kyletoft.se) -- 22nd December 2026 -- [Plaintext available](https://samuel.kyletoft.se/blog/formal-twitter.md)

AI Disclosure: All my logic has been reviewed by an AI, the text is entirely written by me.

There has been a lot of talk about AI in coding over the past year and while it can do a lot of impressive things, the one thing it can never do in our current systems is establish trust or understanding in the human asking for the work to be done.
One proposed solution is to give the AI much more rigorous formal specifications. It's still a step short of formal verification of the actual program, but it sounded interesting enough to try. This post is a part of my adventures in formal specification and AI-implementations, and using them to implement a small Twitter-clone.

## What even is this?

A specification is any document describing the expected behaviour of any system. A formal specification here just refers to a specification written in a way that can be used as a basis for mathematical proofs about it. We'll be using the proof assistant [Agda](https://wiki.portal.chalmers.se/agda/pmwiki.php).

Proof assistants are programming languages + tooling that rely on a correspondence between the language and its type system and some form of formal logic, often using dependent types and Curry-Howard-correspondence. Simply this means that you can encode your desired statement as a type and if you can provide of a value of that type, the statement must be true. Your basic logical building blocks exist in typical functional type systems:

AND (`∧`) is a struct/tuple, OR (`∨`) is a union/enum, IMPLICATION (`→`) is a function, the unit type is TRUE (`⊤`) and the empty type is FALSE (`⊥`).

The slightly more advanced THERE EXISTS (`∃`) and FORALL (`∀`) aren't a part of your normal type systems, but they are here in Agda, so we'll be using them.

All programs are proofs, it's just that most don't prove anything interesting. 42 is a proof that numbers exist.
The important detail is that our language doesn't really have escape hatches outside of defining new axioms (`postulate`s) and all programs must terminate, so we can't just implement a proof of anything through infinite recursion.

The goal here is then to write an Agda program that describes (but doesn't actually implement) our desired behaviour and to then write some proofs about it to show that our specification leads to what we expect. It's a way to make sure your plans are coherent in a computer checkable way, as opposed to plain English which only you can reason about.

## Agda Syntax Primer
<details>
<summary>Hopefully you can skip this, but in case you're not familiar with Haskell-like syntaxes. (Click to expand)</summary>

```agda
a : b
a = c
```
This is a definition of a, with type b of value c. Equivalent to `b a = c` in C-like syntax.

```agda
data Suit : Set where
  Hearts   : Suit
  Spades   : Suit
  Diamonds : Suit
  Clubs    : Suit
```
This is a definition of type `Suit` which is a Rust-style enum with four variants. Note that Agda uses `Set` to be the type of a type (with some caveats for mathematical consistency that aren't relevant for us today).

```agda
data Card : Set where
  Joker  :              Card
  Number : Nat → Suit → Card
```
And just like Rust variants can also carry data. This is the equivalent of:
```rust
enum Card {
    Joker,
    Number(Natural, Suit)
}
```

And our types may be generic over other types:
```agda
data Maybe a : Set where
  Just    : a → Maybe a
  Nothing :     Maybe a
```

but we have one extra power: Some variants may only exist for some types we are generic over:
```agda
data StringOrEmptyType : Set → Set where
  S : String → StringOrEmptyType String
```
`StringOrEmptyType Nat` is a valid type, but the `S` constructor can't construct it, it can only construct values of `StringOrEmptyType String`, so the final type has no values.

```agda
f : ∀ x → y
```

Is a function signature that says something about all values for `x`. In practice this is just a plain function, we don't have partial functions in Agda, but it looks closer to the underlying maths we're trying to communicate, so it bears the implied difference that we're talking about a mathematical property and aren't just writing some function.

There are also a few different syntactic variants:

```agda
∀ x → ...
∀ (x : T) (y : U)→ ...
∀ {x y z} → ...
```

that all mean basically the same thing, leaving different amounts of work up to the compiler to figure out implied context.


```agda
∃[ x ] f x
```

Is read "there exists an x such that f of x". For when we need a proof that doesn't hold for all values x, just at least one. A value of this proof type is just a tuple of the x and the proof. In practice `x ∧ y` is just an alias for `∃[ x ] y`, where x doesn't appear in y. This is an overly complicated type, but leads to less ambiguity when overloading the `_,_`-operator for normal tuples.

`⊥` is the empty type, defined as the "enum" with no constructors. Impossible functions return this type and it typechecks when we can prove that we can never reach a value (or by returning an existing ⊥).

`¬ x` is read "not x" and is an alias for `x → ⊥`. And any operator with a line through is typically an alias for ¬ (that operator), so `x ≢ y` is `¬ (x ≡ y)` and `x ∉ xs` is `¬ (x ∈ xs)`.

Agda doesn't just have `data` for creating types, it also has `record`. A `record` is a struct and can only have one constructor. While it'd be more elegant to just have a `data`-type with just one constructor, compiler internal analysis reasons only allow us to match a value with an irrefutable pattern if it's a record, so we have to use them to not have to use `case_of_`-expressions everywhere.

`{!!}` is a hole. Agda is an *interactive* theorem prover and holes are there to compile anything with just a warning while you're still working on your program.

</details>

## Formal semantics

Despite most people only really being familiar with the word through a dismissive "it's just semantics", semantics are really everything that matters and the saying is wrong. Operational semantics are the part of formal language specifications that describe their behaviour (as opposed to the surface syntax) and have two major strategies of how to write them: Big step and small step. Big step semantics take a bunch of preconditions and present the result. Small step semantics describe the relationship between each step or state of a program.

While a social media platform is not a programming language, we can still use a small step semantics to describe how our state is affected by each incoming request. This means that we want to describe a function from one state and an action received by a user to a new, possibly changed, state and a response, which in Agda is spelt as:

```agda
step : ∀ (state : State) (command : Command) → State ∧ Response
```

(ignoring that there is no built-in, automatically imported `∧`-type. I usually alias `a × b = Σ a (_ → b)`.)

This function doesn't just tell us what steps are valid, however, it also says that all state, command pairs must have a resulting state and response, something we might not want, though in this case we do.

We could also represent it as a type generic over input and output values, with invalid steps being empty:

```agda
data Step : State → Command → State → Response → Set where
```

This has a bit more flexibility up front but doesn't bring totality proofs by default and the error messages are a fair bit worse. We can handwave away how requirements are to be met in practice and it brings us the possibility to model non-deterministic behaviour: when there are multiple valid outcomes of an event. (Think of threads, it's valid for any thread to continue next)

## A First Transition

How do we then describe anything happening?

Let's start with describing the action of sending out a tweet. First we need to actually define our State, Command and Response types. We'll start simple with Posts just being Strings:

```agda
module FormalTwitter where

Post : Set
Post = String

data Command : Set where
  send-tweet : Post → Command

data Response : Set where
  ok : Response

record State : Set where
  constructor state
  field
    all-posts : List Post
```

We can then create our first `Step` constructor:

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List)
open import Agda.Builtin.String                   using (String)

module FormalTwitter where

Post : Set
Post = String

data Command : Set where
  send-tweet : Post → Command

data Response : Set where
  ok : Response

record State : Set where
  constructor state
  field
    all-posts : List Post

-- ## hide end
data Step : State → Command → State → Response → Set where
  successful-post :
    ∀ (before after : State) →
    ∀ (p : Post) →
    Step before (send-tweet p) after ok
```

For any states before and after, and any post p, it is a valid step to transition from before to after with the command `send-tweet p` with the response `ok`.

Except this isn't quite what we want. Our forall bounds are too wide, we don't actually require the post to exist afterwards, so let's fix that.
First we define what it means for a list to contain something and then we add the precondition that the after-list contains the new post:

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List; _∷_)
open import Agda.Builtin.String                   using (String)

module FormalTwitter where

variable a b c : Set

Post : Set
Post = String

data Command : Set where
  send-tweet : Post → Command

data Response : Set where
  ok : Response

record State : Set where
  constructor state
  field
    all-posts : List Post

-- ## hide end
data _∈_ (x : a) : List a → Set where
  -- The pair of an element and the list containing that element
  -- as it's first item proves that the item is in a list
  here  : ∀ {xs}            → x ∈ (x ∷ xs)
  -- The proof that it exists later in a list is also proof that
  -- it exists in the list
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

data Step : State → Command → State → Response → Set where
  successful-post :
    ∀ (before after : State) →
    ∀ (p : Post) →
    p ∈ State.all-posts after →
    Step before (send-tweet p) after ok
```

There, now we've added a requirement that the tweet must also exist after it's been posted. But this is still too relaxed. We have said nothing about keeping all other tweets. And we have made the big mistake I made way too many times before I learned: we have bound ourselves too closely to a specific data structure. Doing this either forces our implementation to use it, in which case why are we writing a spec in Agda instead of just writing the entire program? or it makes us write a bunch of proofs that our final choice of data structures are equivalent with the ones we chose in the spec.

## Abstracting Over the Data Structure

So what to do instead? Lists are already essentially just partial functions of `Nat → a`. Maps are partial functions of `k → v`. So why not just accept this abstraction and go with an opaque function directly?

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe)
open import Agda.Builtin.String                   using (String)

module FormalTwitter where

Post : Set
Post = String

-- ## hide end
record State : Set where
  constructor state
  field
    post-at : Nat → Maybe Post
```

And as we haven't imposed any requirements on order or that the ids are contiguous, let's move the key out to an opaque marker type:

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe)
open import Agda.Builtin.String                   using (String)

-- ## hide end
module FormalTwitter
  (PostId : Set)
  where
-- ## hide start

Post : Set
Post = String
-- ## hide end

record State : Set where
  constructor state
  field
    post-at : PostId → Maybe Post
```

We can then much more easily say what we actually want in our step:

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.String                   using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module FormalTwitter
  (PostId : Set)
  where

Post : Set
Post = String

record State : Set where
  constructor state
  field
    post-at : PostId → Maybe Post

data Command : Set where
  send-tweet : Post → Command

data Response : Set where
  ok : Response

-- ## hide end
data Step : State → Command → State → Response → Set where
  successful-post :
    ∀ (before after : State) →
    ∀ (pid : PostId) →
    ∀ (p : Post) →
    State.post-at before pid ≡ nothing →
    State.post-at after pid  ≡ just p →
    (∀ pid' →
      pid ≢ pid' →
      State.post-at before pid' ≡ State.post-at after pid') →
    Step before (send-tweet p) after ok
```

This opaque marker type is now a type that the entire module is dependent on. Anyone who imports the module will have to provide an actual type here. I did this to separate my model from my implementation details. Our spec doesn't care about cryptography details, we can do that in a different module that just passes on its results to us.

`x ≡ y` is a proof of equality. Constructing it is hard, but it's what all of mathematical proofs is about. For our purposes here we are just going to accept it as a result of the `≟` operator, the fancier equivalent to your typical `==`.

## Authentication and Quantifier Scope

Let's add authentication next. How to represent session tokens is an implementation detail, let's add a dependency on that existing.
We also need the status of a session token, and an account.

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe)
open import Agda.Builtin.String                   using (String)

-- ## hide end
module FormalTwitter
  (PostId SessionId : Set) -- Added SessionId
  where
-- ## hide start

Post : Set
Post = String
-- ## hide end

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account
```

and then we can add them to our `State` type:

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe)
open import Agda.Builtin.String                   using (String)

module FormalTwitter
  (PostId SessionId : Set)
  where

Post : Set
Post = String

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

-- ## hide end
record State : Set where
  constructor state
  field
    post-at    : PostId              → Maybe Post
    account-at : (username : String) → Maybe Account
    session-at : SessionId           → SessionStatus
```

This then introduces a new problem. What if we have a session that points at an account that doesn't exist? We could require a proof of that on every step that touches sessions or accounts, or we could just add a proof to our `State`.

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe; just)
open import Agda.Builtin.String                   using (String)
open import Relation.Binary.PropositionalEquality using (_≡_)

module FormalTwitter
  (PostId SessionId : Set)
  where

Post : Set
Post = String

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record State : Set where
  constructor state
  field
    post-at    : PostId              → Maybe Post
    account-at : (username : String) → Maybe Account
    session-at : SessionId           → SessionStatus

-- ## hide end
    all-sessions-are-valid :
      ∀ {sid username account} →
      session-at sid ≡ active username →
      account-at username ≡ just account
```

Except we have now fallen down the second easy mistake to make! ∀-scoping. While a naïve reading might think this says forall session ids, if there's an active session there, that account must exist, what it actually says is forall session ids, usernames and accounts, if the session id points at an active session for that username then that username must point at all accounts. We can't have usernames pointing at different accounts.

This is not what we want, so how do we fix it? The problem is that a variable that we just need in the conclusion is universally scoped, so we need to narrow it to just the line it's in. That is a use case for ∃, there exists.

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe; just)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_)

module FormalTwitter
  (PostId SessionId : Set)
  where

Post : Set
Post = String

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record State : Set where
  constructor state
  field
    post-at    : PostId              → Maybe Post
    account-at : (username : String) → Maybe Account
    session-at : SessionId           → SessionStatus

-- ## hide end
    only-valid-sessions :
      ∀ {sid username} →
      session-at sid ≡ active username →
      ∃[ account ] account-at username ≡ just account
```

We can then require authentication to tweet:

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Helpers                               using (_∧_)

module FormalTwitter
  (PostId SessionId : Set)
  where

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

-- ## hide end
record Post : Set where
  constructor post
  field
    author : String
    text   : String
-- ## hide start

record State : Set where
  constructor state
  field
    post-at    : PostId              → Maybe Post
    account-at : (username : String) → Maybe Account
    session-at : SessionId           → SessionStatus

    only-valid-sessions :
      ∀ {sid username} →
      session-at sid ≡ active username →
      ∃[ account ] account-at username ≡ just account
-- ## hide end

data Command : Set where
  send-tweet : SessionId → String → Command

-- ## hide start
data Response : Set where
  ok : Response

-- ## hide end
data Step : State → Command → State → Response → Set where
  successful-post :
    ∀ (before after : State) →
    ∀ (pid : PostId) →
    ∀ (sid : SessionId) →
    ∀ (author : String) →
    ∀ (text : String) →
    State.session-at before sid ≡ active author → -- session exists check
    State.post-at before pid    ≡ nothing →
    State.post-at after pid     ≡ just (post author text) →
    (∀ pid' →
      pid ≢ pid' →
      State.post-at before pid' ≡ State.post-at after pid') →
      -- Added new unchanged checks
    State.account-at before ≡ State.account-at after →
    State.session-at before ≡ State.session-at after →
    Step before (send-tweet sid text) after ok
```

And repeat the validity check for usernames in posts against existing accounts:

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe; just)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_)

module FormalTwitter
  (PostId SessionId : Set)
  where

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record Post : Set where
  constructor post
  field
    author : String
    text   : String

-- ## hide end
record State : Set where
  constructor state
  field
    post-at    : PostId              → Maybe Post
    account-at : (username : String) → Maybe Account
    session-at : SessionId           → SessionStatus

    only-valid-sessions :
      ∀ (sid : SessionId) (username : String) →
      session-at sid ≡ active username →
      ∃[ account ] account-at username ≡ just account
    only-valid-post-authors :
      ∀ (pid : PostId) (post : Post) (author : String) →
      post-at pid      ≡ just post →
      Post.author post ≡ author →
      ∃[ account ] account-at author ≡ just account
```

## Chronological Order and Uniqueness

Let's say we also want an ordered list of all posts made in chronological order, newest first.

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List; _∷_)
open import Agda.Builtin.Maybe                    using (Maybe; just)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_)

module FormalTwitter
  (PostId SessionId : Set)
  where

variable a b c : Set

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record Post : Set where
  constructor post
  field
    author : String
    text   : String

data _∈_ (x : a) : List a → Set where
  here  : ∀ {xs}            → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

record State : Set where
  constructor state
  field
    post-at    : PostId              → Maybe Post
    account-at : (username : String) → Maybe Account
    session-at : SessionId           → SessionStatus

    only-valid-sessions :
      ∀ (sid : SessionId) (username : String) →
      session-at sid ≡ active username →
      ∃[ account ] account-at username ≡ just account
    only-valid-post-authors :
      ∀ (pid : PostId) (post : Post) (author : String) →
      post-at pid      ≡ just post →
      Post.author post ≡ author →
      ∃[ account ] account-at author ≡ just account

-- ## hide end
    newest-first : List PostId

    only-valid-posts :
      ∀ (pid : PostId) →
      pid ∈ newest-first →
      ∃[ post ] post-at pid ≡ just post
```

But that only says that all posts in newest-first are real posts, we also want to enforce that every entry in the list is unique. For that we have two choices, we can either make a new list type that enforces this and store a `NoDuplicatesList PostId` instead of a plain `List PostId`. Or we could store a separate proof about the existing list, a `unique : List a → Set`, `no-duplicates : unique newest-first`.

While the former seems harder to make a mistake with, it quickly becomes messy with every list operation that needs to be reimplemented for your new list type and proofs get a lot more involved as you can never have an invalid intermediate state while doing anything.

The same applies to every type we add. Moving the post invariants into each post is not worth it. (Unless there's a brilliant strategy I haven't figured out yet. The idea is still so much nicer.)

To build up to my next point, let's add some more actions:

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List; _∷_)
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Helpers                               using (_∧_; _∈_)

module FormalTwitter
  (PostId SessionId : Set)
  where

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record Post : Set where
  constructor post
  field
    author : String
    text   : String

record State : Set where
  constructor state
  field
    post-at      : PostId              → Maybe Post
    account-at   : (username : String) → Maybe Account
    session-at   : SessionId           → SessionStatus
    newest-first : List PostId

    only-valid-sessions :
      ∀ (sid : SessionId) (username : String) →
      session-at sid ≡ active username →
      ∃[ account ] account-at username ≡ just account
    only-valid-post-authors :
      ∀ (pid : PostId) (post : Post) (author : String) →
      post-at pid      ≡ just post →
      Post.author post ≡ author →
      ∃[ account ] account-at author ≡ just account
    only-valid-posts :
      ∀ (pid : PostId) →
      pid ∈ newest-first →
      ∃[ post ] post-at pid ≡ just post

-- ## hide end
data Command : Set where
  send-tweet : SessionId → String → Command
  get-tweet  : PostId             → Command
  signup     : String → String    → Command
  login      : String → String    → Command

data Response : Set where
  ok        :             Response
  tweet     : Post      → Response
  logged-in : SessionId → Response

data Step : State → Command → State → Response → Set where
  successful-post :
    ∀ (before after : State) →
    ∀ (pid : PostId) →
    ∀ (sid : SessionId) →
    ∀ (author : String) →
    ∀ (text : String) →
    State.session-at before sid ≡ active author →
    State.post-at before pid    ≡ nothing →
    State.post-at after pid     ≡ just (post author text) →
    (∀ pid' →
      pid ≢ pid' →
      State.post-at before pid' ≡ State.post-at after pid') →
    State.account-at before ≡ State.account-at after →
    State.session-at before ≡ State.session-at after →
    Step before (send-tweet sid text) after ok

  successful-get-post :
    ∀ {before p pid} →
    State.post-at before pid ≡ just p →
    Step before (get-tweet pid) before (tweet p)

  successful-create-account :
    ∀ {before after username password} →
    State.account-at before username ≡ nothing →
    State.account-at after username  ≡ just (account password) →
    (∀ username' →
      username ≢ username' →
      State.account-at before username' ≡ State.account-at after username') →
    State.post-at before    ≡ State.post-at after →
    State.session-at before ≡ State.session-at after →
    Step before (signup username password) after ok

  successful-login :
    ∀ {before after username password sid} →
    State.account-at before username ≡ just (account password) →
    State.session-at before sid      ≡ unused →
    State.session-at after sid       ≡ active username →
    (∀ sid' →
      sid ≢ sid' →
      State.session-at before sid' ≡ State.session-at after sid') →
    State.account-at before ≡ State.account-at after →
    State.post-at before    ≡ State.post-at after →
    Step before (login username password) after (logged-in sid)
```

`successful-get-post` gets away with not having all the equality guards by reusing the same variable for its before and after state. Other than that it's just more of the same.

## Totality

At this point we have four actions. Let's try to prove that our model is total, meaning that we have a defined outcome for any input:

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List; _∷_)
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.Sigma                    using (Σ; _,_)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Helpers                               using (_∧_; _∈_)

module FormalTwitter
  (PostId SessionId : Set)
  where

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record Post : Set where
  constructor post
  field
    author : String
    text   : String

record State : Set where
  constructor state
  field
    post-at      : PostId              → Maybe Post
    account-at   : (username : String) → Maybe Account
    session-at   : SessionId           → SessionStatus
    newest-first : List PostId

    only-valid-sessions :
      ∀ (sid : SessionId) (username : String) →
      session-at sid ≡ active username →
      ∃[ acc ] account-at username ≡ just acc

    only-valid-post-authors :
      ∀ (pid : PostId) (p : Post) (author : String) →
      post-at pid   ≡ just p →
      Post.author p ≡ author →
      ∃[ acc ] account-at author ≡ just acc

    only-valid-posts :
      ∀ (pid : PostId) →
      pid ∈ newest-first →
      ∃[ p ] post-at pid ≡ just p

data Command : Set where
  send-tweet : SessionId → String → Command
  get-tweet  : PostId             → Command
  signup     : String → String    → Command
  login      : String → String    → Command

data Response : Set where
  ok        :             Response
  tweet     : Post      → Response
  logged-in : SessionId → Response

data Step : State → Command → State → Response → Set where
  successful-post :
    ∀ (before after : State) (pid : PostId)
      (sid : SessionId) (author : String) (text : String) →
    State.session-at before sid ≡ active author →
    State.post-at before pid    ≡ nothing →
    State.post-at after pid     ≡ just (post author text) →
    (∀ pid' →
      pid ≢ pid' →
      State.post-at before pid' ≡ State.post-at after pid') →
    State.account-at before ≡ State.account-at after →
    State.session-at before ≡ State.session-at after →
    Step before (send-tweet sid text) after ok

  successful-get-post :
    ∀ {before p pid} →
    State.post-at before pid ≡ just p →
    Step before (get-tweet pid) before (tweet p)

  successful-create-account :
    ∀ {before after username password} →
    State.account-at before username ≡ nothing →
    State.account-at after username  ≡ just (account password) →
    (∀ username' →
      username ≢ username' →
      State.account-at before username' ≡ State.account-at after username') →
    State.post-at before    ≡ State.post-at after →
    State.session-at before ≡ State.session-at after →
    Step before (signup username password) after ok

  successful-login :
    ∀ {before after username password sid} →
    State.account-at before username ≡ just (account password) →
    State.session-at before sid      ≡ unused →
    State.session-at after sid       ≡ active username →
    (∀ sid' →
      sid ≢ sid' →
      State.session-at before sid' ≡ State.session-at after sid') →
    State.account-at before ≡ State.account-at after →
    State.post-at before    ≡ State.post-at after →
    Step before (login username password) after (logged-in sid)

-- ## hide end
step-is-total :
  ∀ (before : State) →
  ∀ (cmd : Command) →
  ∃[ after ] ∃[ response ] Step before cmd after response
-- ## hide start
step-is-total = {!!}
-- ## hide end
```

So let's give the first command a shot. First we pattern match on the command to get the variant we're after. Then again on the result of looking up the session in session-at. And then we fill in all the obvious fields (`≡`-requirements in the prerequisites).

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List; _∷_)
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.Sigma                    using (Σ; _,_)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Helpers                               using (_∧_; _∈_)

module FormalTwitter
  (PostId SessionId : Set)
  where

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record Post : Set where
  constructor post
  field
    author : String
    text   : String

record State : Set where
  constructor state
  field
    post-at      : PostId              → Maybe Post
    account-at   : (username : String) → Maybe Account
    session-at   : SessionId           → SessionStatus
    newest-first :                       List PostId

    only-valid-sessions :
      ∀ (sid : SessionId) (username : String) →
      session-at sid ≡ active username →
      ∃[ acc ] account-at username ≡ just acc

    only-valid-post-authors :
      ∀ (pid : PostId) (p : Post) (author : String) →
      post-at pid   ≡ just p →
      Post.author p ≡ author →
      ∃[ acc ] account-at author ≡ just acc

    only-valid-posts :
      ∀ (pid : PostId) →
      pid ∈ newest-first →
      ∃[ p ] post-at pid ≡ just p

data Command : Set where
  send-tweet : SessionId → String → Command
  get-tweet  : PostId             → Command
  signup     : String → String    → Command
  login      : String → String    → Command

data Response : Set where
  ok        :             Response
  tweet     : Post      → Response
  logged-in : SessionId → Response

data Step : State → Command → State → Response → Set where
  successful-post :
    ∀ (before after : State) (pid : PostId)
      (sid : SessionId) (author : String) (text : String) →
    State.session-at before sid ≡ active author →
    State.post-at before pid    ≡ nothing →
    State.post-at after pid     ≡ just (post author text) →
    (∀ pid' →
      pid ≢ pid' →
      State.post-at before pid' ≡ State.post-at after pid') →
    State.account-at before ≡ State.account-at after →
    State.session-at before ≡ State.session-at after →
    Step before (send-tweet sid text) after ok

  successful-get-post :
    ∀ {before p pid} →
    State.post-at before pid ≡ just p →
    Step before (get-tweet pid) before (tweet p)

  successful-create-account :
    ∀ {before after username password} →
    State.account-at before username ≡ nothing →
    State.account-at after username  ≡ just (account password) →
    (∀ username' →
      username ≢ username' →
      State.account-at before username' ≡ State.account-at after username') →
    State.post-at before    ≡ State.post-at after →
    State.session-at before ≡ State.session-at after →
    Step before (signup username password) after ok

  successful-login :
    ∀ {before after username password sid} →
    State.account-at before username ≡ just (account password) →
    State.session-at before sid      ≡ unused →
    State.session-at after sid       ≡ active username →
    (∀ sid' →
      sid ≢ sid' →
      State.session-at before sid' ≡ State.session-at after sid') →
    State.account-at before ≡ State.account-at after →
    State.post-at before    ≡ State.post-at after →
    Step before (login username password) after (logged-in sid)

-- ## hide end
step-is-total :
  ∀ (before : State) →
  ∀ (cmd : Command) →
  ∃[ after ] ∃[ response ] Step before cmd after response
step-is-total before@(state post-at account-at session-at newest-first
                            only-valid-sessions only-valid-post-authors
                            only-valid-posts)
              (send-tweet sid text)
  with session-at sid in sid-is
... | unused = {!!}
... | revoked = {!!}
... | active username =
  let post = post username text
      post-at' = {!!}
      pid = {!!}
      after = state post-at' account-at session-at (pid ∷ newest-first)
                    only-valid-sessions {!!} {!!}
  in after , ok ,
     successful-post before after pid sid username text sid-is {!!} {!!} {!!} {!!} {!!}
step-is-total _ _ = {!!}
```

That gets us pretty far, but still leaves us with a lot of holes (`{!!}`) and two problems:
* We have no way of creating new `PostId`s, or to check them for equality.
* Our spec isn't total in the first place, we haven't defined any behaviour for when authentication fails.

Let's start with the first problem. We already consider the representation of `PostId` to be outside of the scope of this spec, so we might as well require equality and creation operations as well. For creation we also need to carry some form of state if we want to actually show that we're getting a new, unused id every time.

```agda
CreateNew : Set → Set₁
CreateNew type =
  (used : type → Set) →
  ∃[ (used' , sid) ] (¬ (used sid)) ∧ used' sid ∧ (∀ {s} → used s → used' s)
```

Though unfortunately type inference breaks the with the ∃ and using unbounded infinite sets here isn't logically sound, so we'll have to fall back to an uglier version with Σ-types.

```agda
-- ## hide start
open import Agda.Builtin.Sigma                    using (Σ; _,_)
open import Relation.Nullary.Negation.Core        using (¬_)
open import Helpers                               using (_×_; _∧_)

-- ## hide end
CreateNew : Set → Set₁
CreateNew element =
  (used : element → Set) →
  Σ ((element → Set) × element) (λ { (used' , el) → ¬ (used el)
                                                  ∧ used' el
                                                  ∧ (∀ {s} → used s → used' s) })
```

And to use this we must also add our new postid state tracker to our `State` type and an invariant that all pids we use must agree with the postid state tracker.

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List)
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary.Negation.Core        using (¬_)

open import Helpers                               using (_∧_; _∈_)

module FormalTwitter
  (PostId SessionId : Set)
  where

variable a b c : Set

infix 4 _∉_
_∉_ : a → List a → Set
x ∉ xs = ¬ (x ∈ xs)

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record Post : Set where
  constructor post
  field
    author : String
    text   : String

-- ## hide end
-- in record State
-- ## hide start
record State : Set where
  constructor state
  field
    post-at      : PostId              → Maybe Post
    account-at   : (username : String) → Maybe Account
    session-at   : SessionId           → SessionStatus
    newest-first :                       List PostId
-- ## hide end
    used-pids    :                       List PostId

-- ## hide start
    only-valid-sessions :
      ∀ (sid : SessionId) (username : String) →
      session-at sid ≡ active username →
      ∃[ acc ] account-at username ≡ just acc
    only-valid-post-authors :
      ∀ (pid : PostId) (p : Post) (author : String) →
      post-at pid   ≡ just p →
      Post.author p ≡ author →
      ∃[ acc ] account-at author ≡ just acc
    only-valid-posts :
      ∀ (pid : PostId) →
      pid ∈ newest-first →
      ∃[ p ] post-at pid ≡ just p

-- ## hide end
    only-used-pids :
      ∀ (pid : PostId) →
      (pid ∉ used-pids → post-at pid ≡ nothing)
      ∧ (pid ∈ used-pids → post-at pid ≢ nothing)
```

Then we also want equality. At runtime we would be satisfied with booleans, but for proofs we want a type that either carries the proof of equality or a proof of inequality. `a : Set → (x y : a) → (x ≡ y) ∨ ¬ (x ≡ y)`. But for ease of use we'll use the standard library's version of it: `DecidableEquality a`

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List; _∷_)
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.Sigma                    using (Σ; _,_)
open import Agda.Builtin.String                   using (String)
open import Data.Product                          using (∃-syntax)
open import Relation.Binary.Definitions           using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Helpers                               using (_∧_; _∈_; CreateNew)

-- ## hide end
module FormalTwitter
  (PostId SessionId : Set)
  (new-sid : CreateNew SessionId)
  (new-pid : CreateNew PostId)
  (_≟ₚ_  : DecidableEquality PostId)
  (_≟ₛᵢ_ : DecidableEquality SessionId)
  where
```

That allows us to finish the happy paths, though unfortunately the proofs end up being too big to be worth explaining here.

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List; _∷_)
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.Sigma                    using (Σ; _,_)
open import Data.Empty                            using (⊥; ⊥-elim)
open import Data.Product                          using (∃-syntax)
open import Data.String                           using (String)
                                                  renaming (_≟_ to _≟ₛ_)
open import Data.Sum                              using (inj₁; inj₂)
                                                  renaming (_⊎_ to _∨_)
open import Level                                 using (_⊔_)
open import Relation.Binary.Definitions           using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym;
                                                         trans; cong; subst)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no)
open import Relation.Nullary.Negation.Core        using (¬_)

open import Helpers using (_∈_; here; there; _∧_; CreateNew)

module FormalTwitter
  (PostId SessionId : Set)
  (new-sid : CreateNew SessionId)
  (new-pid : CreateNew PostId)
  (_≟ₚ_ : DecidableEquality PostId)
  (_≟ₛᵢ_ : DecidableEquality SessionId)
  where

variable a b c : Set

infix 4 _∉_
_∉_ : a → List a → Set
x ∉ xs = ¬ (x ∈ xs)

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record Post : Set where
  constructor post
  field
    author : String
    text   : String

record State : Set where
  constructor state
  field
    post-at      : PostId              → Maybe Post
    account-at   : (username : String) → Maybe Account
    session-at   : SessionId           → SessionStatus
    newest-first : List PostId

    used-pids : List PostId
    used-sids : List SessionId
    only-valid-sessions :
      ∀ (sid : SessionId) (username : String) →
      session-at sid ≡ active username →
      ∃[ acc ] account-at username ≡ just acc
    only-valid-post-authors :
      ∀ (pid : PostId) (p : Post) (author : String) →
      post-at pid ≡ just p →
      Post.author p ≡ author →
      ∃[ acc ] account-at author ≡ just acc
    only-valid-posts :
      ∀ (pid : PostId) →
      pid ∈ newest-first →
      ∃[ p ] post-at pid ≡ just p
    only-used-pids :
      ∀ (pid : PostId) →
      (pid ∉ used-pids → post-at pid ≡ nothing)
      ∧ (pid ∈ used-pids → post-at pid ≢ nothing)

data Command : Set where
  send-tweet : SessionId → String → Command
  get-tweet  : PostId    → Command
  signup     : String → String → Command
  login      : String → String → Command

data Response : Set where
  ok        :             Response
  tweet     : Post      → Response
  logged-in : SessionId → Response

data Step : State → Command → State → Response → Set where
  successful-post :
    ∀ (before after : State) →
    ∀ (pid : PostId) →
    ∀ (sid : SessionId) →
    ∀ (author : String) →
    ∀ (text : String) →
    State.session-at before sid ≡ active author →
    State.post-at before pid    ≡ nothing →
    State.post-at after pid     ≡ just (post author text) →
    (∀ pid' →
      pid ≢ pid' →
      State.post-at before pid' ≡ State.post-at after pid') →
    State.account-at before ≡ State.account-at after →
    State.session-at before ≡ State.session-at after →
    Step before (send-tweet sid text) after ok

  successful-get-post :
    ∀ {before p pid} →
    State.post-at before pid ≡ just p →
    Step before (get-tweet pid) before (tweet p)

  successful-create-account :
    ∀ {before after username password} →
    State.account-at before username ≡ nothing →
    State.account-at after username  ≡ just (account password) →
    (∀ username' →
      username ≢ username' →
      State.account-at before username' ≡ State.account-at after username') →
    State.post-at before    ≡ State.post-at after →
    State.session-at before ≡ State.session-at after →
    Step before (signup username password) after ok

  successful-login :
    ∀ {before after username password sid} →
    State.account-at before username ≡ just (account password) →
    State.session-at before sid      ≡ unused →
    State.session-at after sid       ≡ active username →
    (∀ sid' →
      sid ≢ sid' →
      State.session-at before sid' ≡ State.session-at after sid') →
    State.account-at before ≡ State.account-at after →
    State.post-at before    ≡ State.post-at after →
    Step before (login username password) after (logged-in sid)

∈-cons : ∀ {x y : a} {xs : List a} → x ∈ y ∷ xs → x ∈ xs ∨ x ≡ y
∈-cons here        = inj₂ refl
∈-cons (there mem) = inj₁ mem

cons-∈ : ∀ {x y : a} {xs : List a} → x ≡ y → x ∈ y ∷ xs
cons-∈ refl = here

add-post : PostId → Post → (PostId → Maybe Post) → PostId → Maybe Post
add-post pid p post-at p' with p' ≟ₚ pid
... | (yes _) = just p
... | (no _)  = post-at p'

add-post-same :
  ∀ {pid p} {post-at : PostId → Maybe Post} →
  add-post pid p post-at pid ≡ just p
add-post-same {pid} with pid ≟ₚ pid
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

add-post-diff :
  ∀ {pid p} {post-at : PostId → Maybe Post} {q} →
  q ≢ pid → add-post pid p post-at q ≡ post-at q
add-post-diff {pid} {q = q} neq with q ≟ₚ pid
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

nothing≢just : ∀ {A : Set} {x : A} → nothing ≢ just x
nothing≢just ()

just≢nothing : ∀ {A : Set} {x : A} → just x ≢ nothing
just≢nothing ()

only-valid-post-authors-step :
  ∀ {pid : PostId} {pnew : Post} {post-at : PostId → Maybe Post}
    {account-at : String → Maybe Account} {username : String} →
  Post.author pnew ≡ username →
  (∃[ acc ] account-at username ≡ just acc) →
  (∀ (pid' : PostId) (p : Post) (author : String) →
    post-at pid' ≡ just p →
    Post.author p ≡ author →
    ∃[ acc ] account-at author ≡ just acc) →
  ∀ (pid' : PostId) (p : Post) (author : String) →
  add-post pid pnew post-at pid' ≡ just p →
  Post.author p ≡ author →
  ∃[ acc ] account-at author ≡ just acc
only-valid-post-authors-step {pid} {pnew} {post-at} {account-at}
  eq-pnew acc-proof old pid' p author eq-post eq-author
  with pid' ≟ₚ pid
... | yes _ =
  let pnew≡p = just-inj eq-post
      username≡author = trans (sym eq-pnew)
                          (trans (cong Post.author pnew≡p) eq-author)
  in subst (λ a → ∃[ acc ] account-at a ≡ just acc)
           username≡author acc-proof
... | no _ =
  old pid' p author eq-post eq-author

only-valid-posts-step :
  ∀ {pid : PostId} {pnew : Post} {post-at : PostId → Maybe Post}
    {newest-first : List PostId} →
  post-at pid ≡ nothing →
  (∀ (p : PostId) → p ∈ newest-first → ∃[ q ] post-at p ≡ just q) →
  ∀ (pid' : PostId) → pid' ∈ (pid ∷ newest-first) →
  ∃[ q ] add-post pid pnew post-at pid' ≡ just q
only-valid-posts-step {pid} {pnew} {post-at} {newest-first}
  pid-nothing old-posts pid' here =
    pnew , add-post-same {pid} {pnew} {post-at}
only-valid-posts-step {pid} {pnew} {post-at} {newest-first}
  pid-nothing old-posts pid' (there mem) =
    let (q , eq-post) = old-posts pid' mem
        pid'≢pid : pid' ≢ pid
        pid'≢pid eq =
          nothing≢just
            (trans (sym (trans (cong post-at eq) pid-nothing)) eq-post)
    in q , trans (add-post-diff {pid} {pnew} {post-at} {pid'} pid'≢pid) eq-post

only-used-pids-step :
  ∀ {pid : PostId} {pnew : Post} {post-at : PostId → Maybe Post}
    {used-pids : List PostId} →
  pid ∉ used-pids →
  (∀ (p : PostId) →
    (p ∉ used-pids → post-at p ≡ nothing)
    ∧ (p ∈ used-pids → post-at p ≢ nothing)) →
  ∀ (p : PostId) →
  (p ∉ (pid ∷ used-pids) → add-post pid pnew post-at p ≡ nothing)
  ∧ (p ∈ (pid ∷ used-pids) → add-post pid pnew post-at p ≢ nothing)
only-used-pids-step {pid} {pnew} {post-at} {used-pids} not-in-old old p =
  (λ not-used' →
     let not-used : p ∉ used-pids
         not-used mem = not-used' (there mem)
         p≢pid : p ≢ pid
         p≢pid eq = not-used' (cons-∈ eq)
         (no-post , _) = old p
     in trans (add-post-diff {pid} {pnew} {post-at} {p} p≢pid)
              (no-post not-used))
  ,
  (λ mem eq → second (∈-cons mem) eq)
  where
    second :
      ∀ {q : PostId} →
      q ∈ used-pids ∨ q ≡ pid →
      add-post pid pnew post-at q ≡ nothing →
      ⊥
    second {q} (inj₁ u) eq =
      let (no-post , has-post) = old q
          q≢pid : q ≢ pid
          q≢pid eqp = not-in-old (subst (λ r → r ∈ used-pids) eqp u)
      in has-post u
           (trans (sym (add-post-diff {pid} {pnew} {post-at} {q} q≢pid))
                  eq)
    second {q} (inj₂ eqp) eq =
      just≢nothing
        (trans (sym (add-post-same {pid} {pnew} {post-at}))
               (subst (λ r → add-post pid pnew post-at r ≡ nothing)
                      eqp eq))

add-account : String → Account → (String → Maybe Account) → String → Maybe Account
add-account username acc account-at u with u ≟ₛ username
... | yes _ = just acc
... | no _  = account-at u

add-account-same :
  ∀ {username acc} {account-at : String → Maybe Account} →
  add-account username acc account-at username ≡ just acc
add-account-same {username} with username ≟ₛ username
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

add-account-diff :
  ∀ {username acc} {account-at : String → Maybe Account} {u} →
  u ≢ username → add-account username acc account-at u ≡ account-at u
add-account-diff {username} {u = u} neq with u ≟ₛ username
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

set-session : SessionId → SessionStatus → (SessionId → SessionStatus) → SessionId → SessionStatus
set-session sid status session-at s with s ≟ₛᵢ sid
... | yes _ = status
... | no _  = session-at s

set-session-same :
  ∀ {sid status} {session-at : SessionId → SessionStatus} →
  set-session sid status session-at sid ≡ status
set-session-same {sid} with sid ≟ₛᵢ sid
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

set-session-diff :
  ∀ {sid status} {session-at : SessionId → SessionStatus} {s} →
  s ≢ sid → set-session sid status session-at s ≡ session-at s
set-session-diff {sid} {s = s} neq with s ≟ₛᵢ sid
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

active-inj : ∀ {u v : String} → active u ≡ active v → u ≡ v
active-inj refl = refl

unused-if-not-active :
  ∀ {before : State} {sid : SessionId} →
  ¬ (State.session-at before sid ≢ unused) →
  State.session-at before sid ≡ unused
unused-if-not-active {before} {sid} not-not-unused with State.session-at before sid
... | unused = refl
... | active _ = ⊥-elim (not-not-unused (λ ()))
... | revoked = ⊥-elim (not-not-unused (λ ()))

add-account-valid-sessions :
  ∀ {username password : String}
    {account-at : String → Maybe Account}
    {session-at : SessionId → SessionStatus} →
  (∀ (sid : SessionId) (u : String) →
    session-at sid ≡ active u →
    ∃[ acc ] account-at u ≡ just acc) →
  ∀ (sid : SessionId) (u : String) →
  session-at sid ≡ active u →
  ∃[ acc ] add-account username (account password) account-at u ≡ just acc
add-account-valid-sessions {username} {password} old sid u eq
  with u ≟ₛ username
... | yes u≡username =
  account password , refl
... | no u≢username = old sid u eq

add-account-valid-authors :
  ∀ {username password : String}
    {account-at : String → Maybe Account}
    {post-at : PostId → Maybe Post} →
  (∀ (pid : PostId) (p : Post) (author : String) →
    post-at pid ≡ just p →
    Post.author p ≡ author →
    ∃[ acc ] account-at author ≡ just acc) →
  ∀ (pid : PostId) (p : Post) (author : String) →
  post-at pid ≡ just p →
  Post.author p ≡ author →
  ∃[ acc ] add-account username (account password) account-at author
           ≡ just acc
add-account-valid-authors {username} {password} old
  pid p author eq-post eq-author
  with author ≟ₛ username
... | yes author≡username =
  account password , refl
... | no author≢username = old pid p author eq-post eq-author

set-session-valid-sessions :
  ∀ {sid : SessionId} {username : String}
    {account-at : String → Maybe Account}
    {session-at : SessionId → SessionStatus} →
  (∃[ acc ] account-at username ≡ just acc) →
  (∀ (sid' : SessionId) (u : String) →
    session-at sid' ≡ active u →
    ∃[ acc ] account-at u ≡ just acc) →
  ∀ (sid' : SessionId) (u : String) →
  set-session sid (active username) session-at sid' ≡ active u →
  ∃[ acc ] account-at u ≡ just acc
set-session-valid-sessions {sid} {username} {account-at}
  account-exists old sid' u eq-session
  with sid' ≟ₛᵢ sid
... | yes sid'≡sid =
  let username≡u : username ≡ u
      username≡u = active-inj eq-session
      (acc , acc-eq) = account-exists
  in acc ,
     subst (λ x → account-at x ≡ just acc)
           username≡u
           acc-eq
... | no sid'≢sid = old sid' u eq-session

-- ## hide end
login-happy-path :
  (username password password' : String) → (before : State) →
  State.account-at before username ≡ just (account password') →
  password ≡ password' →
  ∃[ after ] ∃[ response ] Step before (login username password) after response
-- ## hide start
login-happy-path username password password'
                 before@(state post-at account-at session-at newest-first
                               used-pids used-sids
                               only-valid-sessions only-valid-post-authors
                               only-valid-posts only-used-pids)
                 username-is eq =
  let
    P s = s ∈ used-sids ∨ session-at s ≢ unused
    (_ , sid) , (not-used , _ , _) = new-sid P
    used-sids' = sid ∷ used-sids
    session-at' = set-session sid (active username) session-at
    session-at-unused =
      unused-if-not-active {before}
        (λ not-unused → not-used (inj₂ not-unused))
    account-proof =
      trans username-is (cong (λ p → just (account p)) (sym eq))
    account-exists = account password , account-proof
    only-valid-sessions' =
      set-session-valid-sessions account-exists only-valid-sessions
    after = state post-at account-at session-at' newest-first
                  used-pids used-sids'
                  only-valid-sessions'
                  only-valid-post-authors
                  only-valid-posts
                  only-used-pids
    others-preserved = λ sid' sid≢sid' →
      let sid'≢sid : sid' ≢ sid
          sid'≢sid eq = sid≢sid' (sym eq)
      in sym (set-session-diff sid'≢sid)
  in after , logged-in sid ,
     successful-login account-proof session-at-unused
       set-session-same others-preserved refl refl
-- ## hide end

send-tweet-happy-path :
  (before : State) → (sid : SessionId) → (author text : String) →
  State.session-at before sid ≡ active author →
  ∃[ after ] ∃[ response ] Step before (send-tweet sid text) after response
-- ## hide start
send-tweet-happy-path
  before@(state post-at account-at session-at newest-first
                  used-pids used-sids
                  only-valid-sessions only-valid-post-authors
                  only-valid-posts only-used-pids)
  sid author text sid-is =
  let post = post author text
      (_ , pid) , (not-in-old , _ , _) = new-pid (λ p → p ∈ used-pids)
      used-pids' = pid ∷ used-pids
      post-at' = add-post pid post post-at
      acc-proof = only-valid-sessions sid author sid-is
      pid-nothing = let (no-post , _) = only-used-pids pid
                    in no-post not-in-old
      only-valid-post-authors' =
        only-valid-post-authors-step
          refl acc-proof only-valid-post-authors
      only-valid-posts' =
        only-valid-posts-step
          pid-nothing only-valid-posts
      only-used-pids' =
        only-used-pids-step
          not-in-old only-used-pids
      after = state post-at' account-at session-at (pid ∷ newest-first)
                    used-pids' used-sids
                    only-valid-sessions
                    only-valid-post-authors'
                    only-valid-posts'
                    only-used-pids'
      before-pid-nothing = pid-nothing
      after-pid-just = add-post-same {pid} {post} {post-at}
      others-preserved = λ pid' pid≢pid' →
        let pid'≢pid eq = pid≢pid' (sym eq)
        in sym (add-post-diff pid'≢pid)
  in after , ok , successful-post before after pid sid author text sid-is
       before-pid-nothing after-pid-just others-preserved refl refl
-- ## hide end

get-tweet-happy-path :
  (before : State) → (pid : PostId) → (p : Post) →
  State.post-at before pid ≡ just p →
  ∃[ after ] ∃[ response ] Step before (get-tweet pid) after response
-- ## hide start
get-tweet-happy-path before pid p pid-is =
  before , tweet p , successful-get-post pid-is
-- ## hide end

signup-happy-path :
  (before : State) → (username password : String) →
  State.account-at before username ≡ nothing →
  ∃[ after ] ∃[ response ] Step before (signup username password) after response
-- ## hide start
signup-happy-path
  before@(state post-at account-at session-at newest-first
                  used-pids used-sids
                  only-valid-sessions only-valid-post-authors
                  only-valid-posts only-used-pids)
  username password username-is =
  let
    account-at' = add-account username (account password) account-at
    only-valid-sessions' =
      add-account-valid-sessions only-valid-sessions
    only-valid-post-authors' =
      add-account-valid-authors only-valid-post-authors
    after = state post-at account-at' session-at newest-first
                  used-pids used-sids
                  only-valid-sessions'
                  only-valid-post-authors'
                  only-valid-posts
                  only-used-pids
    others-preserved = λ username' username≢username' →
      let username'≢username : username' ≢ username
          username'≢username eq = username≢username' (sym eq)
      in sym (add-account-diff username'≢username)
  in after , ok ,
     successful-create-account username-is (add-account-same {username})
       others-preserved refl refl
-- ## hide end

step-is-total :
  ∀ (before : State) →
  ∀ (cmd : Command) →
  ∃[ after ] ∃[ response ] Step before cmd after response
step-is-total before (send-tweet sid text)
  with State.session-at before sid in sid-is
... | unused = {!!}
... | revoked = {!!}
... | active username =
  send-tweet-happy-path before sid username text sid-is
step-is-total before (get-tweet pid) with State.post-at before pid in pid-is
... | nothing = {!!}
... | just p = get-tweet-happy-path before pid p pid-is
step-is-total before (signup username password)
  with State.account-at before username in username-is
... | just x  = {!!}
... | nothing = signup-happy-path before username password username-is
step-is-total before (login username password)
  with State.account-at before username in username-is
... | nothing = {!!}
... | just (account password')
  with password ≟ₛ password'
... | no neq = {!!}
... | yes password-is = login-happy-path username password password'
                                         before username-is password-is
```

## Adding Failure Cases

Which leads us back to the other issue: our spec not being total. The eagle eyed reader picked up on this when I not so subtly named all our rules `successful-*`. Adding the failure cases isn't hard and doesn't introduce any new gotchas, the my point is just to keep the totality proof up to date with your spec and to introduce it early. If you're not writing it as a function it's very easy to fall into the trap of missing some case and if you're not writing your proofs manually, it's easy to just blame the computer for being too dumb to figure out the proofs when it's an impossible task.

```agda
-- ## hide start
open import Agda.Builtin.List                     using (List; _∷_)
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Agda.Builtin.Sigma                    using (Σ; _,_)
open import Data.Empty                            using (⊥; ⊥-elim)
open import Data.Product                          using (∃-syntax)
open import Data.String                           using (String)
                                                  renaming (_≟_ to _≟ₛ_)
open import Data.Sum                              using (inj₁; inj₂)
                                                  renaming (_⊎_ to _∨_)
open import Level                                 using (_⊔_)
open import Relation.Binary.Definitions           using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym;
                                                         trans; cong; subst)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no)
open import Relation.Nullary.Negation.Core        using (¬_)

open import Helpers                               using (_∈_; here; there; _∧_; CreateNew)

module FormalTwitter
  (PostId SessionId : Set)
  (new-sid : CreateNew SessionId)
  (new-pid : CreateNew PostId)
  (_≟ₚ_ : DecidableEquality PostId)
  (_≟ₛᵢ_ : DecidableEquality SessionId)
  where

variable a b c : Set

infix 4 _∉_
_∉_ : a → List a → Set
x ∉ xs = ¬ (x ∈ xs)

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (username : String) → SessionStatus
  revoked : SessionStatus

data Account : Set where
  account : (password : String) → Account

record Post : Set where
  constructor post
  field
    author : String
    text   : String

record State : Set where
  constructor state
  field
    post-at      : PostId              → Maybe Post
    account-at   : (username : String) → Maybe Account
    session-at   : SessionId           → SessionStatus
    newest-first : List PostId

    used-pids : List PostId
    used-sids : List SessionId
    only-valid-sessions :
      ∀ (sid : SessionId) (username : String) →
      session-at sid ≡ active username →
      ∃[ acc ] account-at username ≡ just acc

    only-valid-post-authors :
      ∀ (pid : PostId) (p : Post) (author : String) →
      post-at pid ≡ just p →
      Post.author p ≡ author →
      ∃[ acc ] account-at author ≡ just acc

    only-valid-posts :
      ∀ (pid : PostId) →
      pid ∈ newest-first →
      ∃[ p ] post-at pid ≡ just p

    only-used-pids :
      ∀ (pid : PostId) →
      (pid ∉ used-pids → post-at pid ≡ nothing)
      ∧ (pid ∈ used-pids → post-at pid ≢ nothing)

data Command : Set where
  send-tweet : SessionId → String → Command
  get-tweet  : PostId    → Command
  signup     : String → String → Command
  login      : String → String → Command

-- ## hide end
data Response : Set where
  ok             :             Response
  tweet          : Post      → Response
  logged-in      : SessionId → Response
  auth-error     :             Response
  not-found      :             Response
  account-exists :             Response

extract-sid : Command → Maybe SessionId
extract-sid (send-tweet sid _) = just sid
extract-sid _                  = nothing

data Step : State → Command → State → Response → Set where
-- ## hide start
  successful-post :
    ∀ (before after : State) → (pid : PostId)
      (sid : SessionId) → (author : String) → (text : String) →
    State.session-at before sid ≡ active author →
    State.post-at before pid    ≡ nothing →
    State.post-at after pid     ≡ just (post author text) →
    (∀ pid' →
      pid ≢ pid' →
      State.post-at before pid' ≡ State.post-at after pid') →
    State.account-at before ≡ State.account-at after →
    State.session-at before ≡ State.session-at after →
    Step before (send-tweet sid text) after ok

-- ## hide end
  auth-error :
    ∀ {before sid cmd} →
    extract-sid cmd ≡ just sid →
    (∀ author → State.session-at before sid ≢ active author) →
    Step before cmd before auth-error
-- ## hide start

  successful-get-post :
    ∀ {before p pid} →
    State.post-at before pid ≡ just p →
    Step before (get-tweet pid) before (tweet p)
-- ## hide end

  post-does-not-exist :
    ∀ {before pid} →
    State.post-at before pid ≡ nothing →
    Step before (get-tweet pid) before not-found
-- ## hide start

  successful-create-account :
    ∀ {before after username password} →
    State.account-at before username ≡ nothing →
    State.account-at after username  ≡ just (account password) →
    (∀ username' →
      username ≢ username' →
      State.account-at before username' ≡ State.account-at after username') →
    State.post-at before    ≡ State.post-at after →
    State.session-at before ≡ State.session-at after →
    Step before (signup username password) after ok
-- ## hide end

  failed-create-account :
    ∀ {before username password} →
    State.account-at before username ≢ nothing →
    Step before (signup username password) before account-exists
-- ## hide start

  successful-login :
    ∀ {before after username password sid} →
    State.account-at before username ≡ just (account password) →
    State.session-at before sid      ≡ unused →
    State.session-at after sid       ≡ active username →
    (∀ sid' →
      sid ≢ sid' →
      State.session-at before sid' ≡ State.session-at after sid') →
    State.account-at before ≡ State.account-at after →
    State.post-at before    ≡ State.post-at after →
    Step before (login username password) after (logged-in sid)
-- ## hide end

  failed-login-missing-account :
    ∀ {before username password} →
    State.account-at before username ≡ nothing →
    Step before (login username password) before auth-error

  failed-login-wrong-password :
    ∀ {before username password password'} →
    State.account-at before username ≡ just (account password') →
    password ≢ password' →
    Step before (login username password) before auth-error

-- ## hide start

∈-cons : ∀ {x y : a} {xs : List a} → x ∈ y ∷ xs → x ∈ xs ∨ x ≡ y
∈-cons here        = inj₂ refl
∈-cons (there mem) = inj₁ mem

cons-∈ : ∀ {x y : a} {xs : List a} → x ≡ y → x ∈ y ∷ xs
cons-∈ refl = here

add-post : PostId → Post → (PostId → Maybe Post) → PostId → Maybe Post
add-post pid p post-at p' with p' ≟ₚ pid
... | (yes _) = just p
... | (no _)  = post-at p'

add-post-same :
  ∀ {pid p} {post-at : PostId → Maybe Post} →
  add-post pid p post-at pid ≡ just p
add-post-same {pid} with pid ≟ₚ pid
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

add-post-diff :
  ∀ {pid p} {post-at : PostId → Maybe Post} {q} →
  q ≢ pid → add-post pid p post-at q ≡ post-at q
add-post-diff {pid} {q = q} neq with q ≟ₚ pid
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

nothing≢just : ∀ {A : Set} {x : A} → nothing ≢ just x
nothing≢just ()

just≢nothing : ∀ {A : Set} {x : A} → just x ≢ nothing
just≢nothing ()

only-valid-post-authors-step :
  ∀ {pid : PostId} {pnew : Post} {post-at : PostId → Maybe Post}
    {account-at : String → Maybe Account} {username : String} →
  Post.author pnew ≡ username →
  (∃[ acc ] account-at username ≡ just acc) →
  (∀ (pid' : PostId) (p : Post) (author : String) →
    post-at pid' ≡ just p →
    Post.author p ≡ author →
    ∃[ acc ] account-at author ≡ just acc) →
  ∀ (pid' : PostId) (p : Post) (author : String) →
  add-post pid pnew post-at pid' ≡ just p →
  Post.author p ≡ author →
  ∃[ acc ] account-at author ≡ just acc
only-valid-post-authors-step {pid} {pnew} {post-at} {account-at}
  eq-pnew acc-proof old pid' p author eq-post eq-author
  with pid' ≟ₚ pid
... | yes _ =
  let pnew≡p = just-inj eq-post
      username≡author = trans (sym eq-pnew)
                          (trans (cong Post.author pnew≡p) eq-author)
  in subst (λ a → ∃[ acc ] account-at a ≡ just acc)
           username≡author acc-proof
... | no _ =
  old pid' p author eq-post eq-author

only-valid-posts-step :
  ∀ {pid : PostId} {pnew : Post} {post-at : PostId → Maybe Post}
    {newest-first : List PostId} →
  post-at pid ≡ nothing →
  (∀ (p : PostId) → p ∈ newest-first → ∃[ q ] post-at p ≡ just q) →
  ∀ (pid' : PostId) → pid' ∈ (pid ∷ newest-first) →
  ∃[ q ] add-post pid pnew post-at pid' ≡ just q
only-valid-posts-step {pid} {pnew} {post-at} {newest-first}
  pid-nothing old-posts pid' here =
    pnew , add-post-same {pid} {pnew} {post-at}
only-valid-posts-step {pid} {pnew} {post-at} {newest-first}
  pid-nothing old-posts pid' (there mem) =
    let (q , eq-post) = old-posts pid' mem
        pid'≢pid : pid' ≢ pid
        pid'≢pid eq =
          nothing≢just
            (trans (sym (trans (cong post-at eq) pid-nothing)) eq-post)
    in q , trans (add-post-diff {pid} {pnew} {post-at} {pid'} pid'≢pid) eq-post

only-used-pids-step :
  ∀ {pid : PostId} {pnew : Post} {post-at : PostId → Maybe Post}
    {used-pids : List PostId} →
  pid ∉ used-pids →
  (∀ (p : PostId) →
    (p ∉ used-pids → post-at p ≡ nothing)
    ∧ (p ∈ used-pids → post-at p ≢ nothing)) →
  ∀ (p : PostId) →
  (p ∉ (pid ∷ used-pids) → add-post pid pnew post-at p ≡ nothing)
  ∧ (p ∈ (pid ∷ used-pids) → add-post pid pnew post-at p ≢ nothing)
only-used-pids-step {pid} {pnew} {post-at} {used-pids} not-in-old old p =
  (λ not-used' →
     let not-used : p ∉ used-pids
         not-used mem = not-used' (there mem)
         p≢pid : p ≢ pid
         p≢pid eq = not-used' (cons-∈ eq)
         (no-post , _) = old p
     in trans (add-post-diff {pid} {pnew} {post-at} {p} p≢pid)
              (no-post not-used))
  ,
  (λ mem eq → second (∈-cons mem) eq)
  where
    second :
      ∀ {q : PostId} →
      q ∈ used-pids ∨ q ≡ pid →
      add-post pid pnew post-at q ≡ nothing →
      ⊥
    second {q} (inj₁ u) eq =
      let (no-post , has-post) = old q
          q≢pid : q ≢ pid
          q≢pid eqp = not-in-old (subst (λ r → r ∈ used-pids) eqp u)
      in has-post u
           (trans (sym (add-post-diff {pid} {pnew} {post-at} {q} q≢pid))
                  eq)
    second {q} (inj₂ eqp) eq =
      just≢nothing
        (trans (sym (add-post-same {pid} {pnew} {post-at}))
               (subst (λ r → add-post pid pnew post-at r ≡ nothing)
                      eqp eq))

add-account : String → Account → (String → Maybe Account) → String → Maybe Account
add-account username acc account-at u with u ≟ₛ username
... | yes _ = just acc
... | no _  = account-at u

add-account-same :
  ∀ {username acc} {account-at : String → Maybe Account} →
  add-account username acc account-at username ≡ just acc
add-account-same {username} with username ≟ₛ username
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

add-account-diff :
  ∀ {username acc} {account-at : String → Maybe Account} {u} →
  u ≢ username → add-account username acc account-at u ≡ account-at u
add-account-diff {username} {u = u} neq with u ≟ₛ username
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

set-session : SessionId → SessionStatus → (SessionId → SessionStatus) → SessionId → SessionStatus
set-session sid status session-at s with s ≟ₛᵢ sid
... | yes _ = status
... | no _  = session-at s

set-session-same :
  ∀ {sid status} {session-at : SessionId → SessionStatus} →
  set-session sid status session-at sid ≡ status
set-session-same {sid} with sid ≟ₛᵢ sid
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

set-session-diff :
  ∀ {sid status} {session-at : SessionId → SessionStatus} {s} →
  s ≢ sid → set-session sid status session-at s ≡ session-at s
set-session-diff {sid} {s = s} neq with s ≟ₛᵢ sid
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

active-inj : ∀ {u v : String} → active u ≡ active v → u ≡ v
active-inj refl = refl

unused≢active : ∀ {u : String} → unused ≢ active u
unused≢active ()

revoked≢active : ∀ {u : String} → revoked ≢ active u
revoked≢active ()

unused-if-not-active :
  ∀ {before : State} {sid : SessionId} →
  ¬ (State.session-at before sid ≢ unused) →
  State.session-at before sid ≡ unused
unused-if-not-active {before} {sid} not-not-unused with State.session-at before sid
... | unused = refl
... | active _ = ⊥-elim (not-not-unused (λ ()))
... | revoked = ⊥-elim (not-not-unused (λ ()))

add-account-valid-sessions :
  ∀ {username password : String}
    {account-at : String → Maybe Account}
    {session-at : SessionId → SessionStatus} →
  (∀ (sid : SessionId) (u : String) →
    session-at sid ≡ active u →
    ∃[ acc ] account-at u ≡ just acc) →
  ∀ (sid : SessionId) (u : String) →
  session-at sid ≡ active u →
  ∃[ acc ] add-account username (account password) account-at u ≡ just acc
add-account-valid-sessions {username} {password} old sid u eq
  with u ≟ₛ username
... | yes u≡username =
  account password , refl
... | no u≢username = old sid u eq

add-account-valid-authors :
  ∀ {username password : String}
    {account-at : String → Maybe Account}
    {post-at : PostId → Maybe Post} →
  (∀ (pid : PostId) (p : Post) (author : String) →
    post-at pid ≡ just p →
    Post.author p ≡ author →
    ∃[ acc ] account-at author ≡ just acc) →
  ∀ (pid : PostId) (p : Post) (author : String) →
  post-at pid ≡ just p →
  Post.author p ≡ author →
  ∃[ acc ] add-account username (account password) account-at author
           ≡ just acc
add-account-valid-authors {username} {password} old
  pid p author eq-post eq-author
  with author ≟ₛ username
... | yes author≡username =
  account password , refl
... | no author≢username = old pid p author eq-post eq-author

set-session-valid-sessions :
  ∀ {sid : SessionId} {username : String}
    {account-at : String → Maybe Account}
    {session-at : SessionId → SessionStatus} →
  (∃[ acc ] account-at username ≡ just acc) →
  (∀ (sid' : SessionId) (u : String) →
    session-at sid' ≡ active u →
    ∃[ acc ] account-at u ≡ just acc) →
  ∀ (sid' : SessionId) (u : String) →
  set-session sid (active username) session-at sid' ≡ active u →
  ∃[ acc ] account-at u ≡ just acc
set-session-valid-sessions {sid} {username} {account-at}
  acc-exists old sid' u eq-session
  with sid' ≟ₛᵢ sid
... | yes sid'≡sid =
  let username≡u : username ≡ u
      username≡u = active-inj eq-session
      (acc , acc-eq) = acc-exists
  in acc ,
     subst (λ x → account-at x ≡ just acc)
           username≡u
           acc-eq
... | no sid'≢sid = old sid' u eq-session

login-happy-path :
  (username password password' : String) → (before : State) →
  State.account-at before username ≡ just (account password') →
  password ≡ password' →
  ∃[ after ] ∃[ response ] Step before (login username password) after response
login-happy-path username password password'
                 before@(state post-at account-at session-at newest-first
                               used-pids used-sids
                               only-valid-sessions only-valid-post-authors
                               only-valid-posts only-used-pids)
                 username-is eq =
  let
    P s = s ∈ used-sids ∨ session-at s ≢ unused
    (_ , sid) , (not-used , _ , _) = new-sid P
    used-sids' = sid ∷ used-sids
    session-at' = set-session sid (active username) session-at
    session-at-unused =
      unused-if-not-active {before}
        (λ not-unused → not-used (inj₂ not-unused))
    account-proof =
      trans username-is (cong (λ p → just (account p)) (sym eq))
    acc-exists = account password , account-proof
    only-valid-sessions' =
      set-session-valid-sessions acc-exists only-valid-sessions
    after = state post-at account-at session-at' newest-first
                  used-pids used-sids'
                  only-valid-sessions'
                  only-valid-post-authors
                  only-valid-posts
                  only-used-pids
    others-preserved = λ sid' sid≢sid' →
      let sid'≢sid : sid' ≢ sid
          sid'≢sid eq = sid≢sid' (sym eq)
      in sym (set-session-diff sid'≢sid)
  in after , logged-in sid ,
     successful-login account-proof session-at-unused
       set-session-same others-preserved refl refl

send-tweet-happy-path :
  (before : State) → (sid : SessionId) → (author text : String) →
  State.session-at before sid ≡ active author →
  ∃[ after ] ∃[ response ] Step before (send-tweet sid text) after response
send-tweet-happy-path
  before@(state post-at account-at session-at newest-first
                  used-pids used-sids
                  only-valid-sessions only-valid-post-authors
                  only-valid-posts only-used-pids)
  sid author text sid-is =
  let post = post author text
      (_ , pid) , (not-in-old , _ , _) = new-pid (λ p → p ∈ used-pids)
      used-pids' = pid ∷ used-pids
      post-at' = add-post pid post post-at
      acc-proof = only-valid-sessions sid author sid-is
      pid-nothing = let (no-post , _) = only-used-pids pid
                    in no-post not-in-old
      only-valid-post-authors' =
        only-valid-post-authors-step
          refl acc-proof only-valid-post-authors
      only-valid-posts' =
        only-valid-posts-step
          pid-nothing only-valid-posts
      only-used-pids' =
        only-used-pids-step
          not-in-old only-used-pids
      after = state post-at' account-at session-at (pid ∷ newest-first)
                    used-pids' used-sids
                    only-valid-sessions
                    only-valid-post-authors'
                    only-valid-posts'
                    only-used-pids'
      before-pid-nothing = pid-nothing
      after-pid-just = add-post-same {pid} {post} {post-at}
      others-preserved = λ pid' pid≢pid' →
        let pid'≢pid eq = pid≢pid' (sym eq)
        in sym (add-post-diff pid'≢pid)
  in after , ok , successful-post before after pid sid author text sid-is
       before-pid-nothing after-pid-just others-preserved refl refl

get-tweet-happy-path :
  (before : State) → (pid : PostId) → (p : Post) →
  State.post-at before pid ≡ just p →
  ∃[ after ] ∃[ response ] Step before (get-tweet pid) after response
get-tweet-happy-path before pid p pid-is =
  before , tweet p , successful-get-post pid-is

signup-happy-path :
  (before : State) → (username password : String) →
  State.account-at before username ≡ nothing →
  ∃[ after ] ∃[ response ] Step before (signup username password) after response
signup-happy-path
  before@(state post-at account-at session-at newest-first
                  used-pids used-sids
                  only-valid-sessions only-valid-post-authors
                  only-valid-posts only-used-pids)
  username password username-is =
  let
    account-at' = add-account username (account password) account-at
    only-valid-sessions' =
      add-account-valid-sessions only-valid-sessions
    only-valid-post-authors' =
      add-account-valid-authors only-valid-post-authors
    after = state post-at account-at' session-at newest-first
                  used-pids used-sids
                  only-valid-sessions'
                  only-valid-post-authors'
                  only-valid-posts
                  only-used-pids
    others-preserved = λ username' username≢username' →
      let username'≢username : username' ≢ username
          username'≢username eq = username≢username' (sym eq)
      in sym (add-account-diff username'≢username)
  in after , ok ,
     successful-create-account username-is (add-account-same {username})
       others-preserved refl refl

step-is-total :
  ∀ (before : State) →
  ∀ (cmd : Command) →
  ∃[ after ] ∃[ response ] Step before cmd after response
step-is-total before (send-tweet sid text)
  with State.session-at before sid in sid-is
... | unused =
  before , auth-error ,
  auth-error {before} {sid} {send-tweet sid text} refl
    (λ author eq → unused≢active (trans (sym sid-is) eq))
... | revoked =
  before , auth-error ,
  auth-error {before} {sid} {send-tweet sid text} refl
    (λ author eq → revoked≢active (trans (sym sid-is) eq))
... | active username =
  send-tweet-happy-path before sid username text sid-is
step-is-total before (get-tweet pid) with State.post-at before pid in pid-is
... | nothing = before , not-found , post-does-not-exist pid-is
... | just p = get-tweet-happy-path before pid p pid-is
step-is-total before (signup username password)
  with State.account-at before username in username-is
... | just x =
  before , account-exists ,
  failed-create-account (λ eq → just≢nothing (trans (sym username-is) eq))
... | nothing = signup-happy-path before username password username-is
step-is-total before (login username password)
  with State.account-at before username in username-is
... | nothing =
  before , auth-error , failed-login-missing-account username-is
... | just (account password')
  with password ≟ₛ password'
... | no neq =
  before , auth-error , failed-login-wrong-password username-is neq
... | yes password-is = login-happy-path username password password'
                                         before username-is password-is
-- ## hide end
```

Continuing from here should be rather straight forward and require few additional concepts. We have  a formal spec now and have explored writing some proofs against it. With some more features we could write more interesting (and hopefully less complicated) proofs such as:

```agda
CantReplyToDeletedTweet =
  ∀ {before after sid txt parent pid post} →
  State.post-at before parent ≡ just post →
  Post.status post            ≡ deleted →
  ¬ Step before (publish sid txt (just parent)) after (created-post pid)

CantReplyToTweetYouCantRead =
  ∀ {before after sid pid txt parent} →
  ¬ CanReadPost before sid parent →
  ¬ Step before (publish sid txt (just parent)) after (created-post pid)

FailedDeleteDoesNothing =
  ∀ {before after sid pid status} →
  Step before (delete sid pid) after status →
  status ≢ success →
  before ≡ after

-- (Implementations omitted)
```

The last tip I have for you is to write your proofs in negation of what you have written in the spec, or else you'll just end up calling the rule you've written. So for the examples above, if we have a rule that says you can only reply to posts you can read, the proof would be to say you can't reply to posts you can't read.

## Conclusion

I hope I've shown that writing formal specs isn't too complicated even if there are a lot of easy traps to fall into and especially if you're leaving the proofs to your agents. I also want to repeat the point from the introduction that formal verification (not specification) is only as good as the spec you're proving compliance with. It's trivial to just specify whatever actual behaviour you have if you write the spec afterwards and this helps no one.

I also hope I've piqued your interest in seeing how this works out as a basis for more reliable software when we can't review it all by hand any more.

In the next part we'll explore how it went to have a couple of different small AI models implement this clone based only upon the spec. The repo containing the full original code can be found [here](https://github.com/SKyletoft/formal-twitter).
