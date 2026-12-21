# My Adventures In Formal Specification - Writing the spec

Samuel Kyletoft -- [samuel@kyletoft.se](mailto:samuel@kyletoft.se) -- 17th December 2026 [REMEBMER TO UPDATE ME] -- [Plaintext available](https://samuel.kyletoft.se/blog/formal-twitter.md)

*Who is this for? Assumed background?*

Should I just use record syntax?

AI Disclosure: All my logic has been reviewed by an AI because I am an idiot.

There has been a lot of talk about AI in coding over the past year and while it can do a lot of impressive things, the one thing it can never do in our current systems is establish trust or understanding in the human asking for the work to be done.
One proposed solution is to give the AI much more rigorous formal specifications. It's still a step short of formal verification of the actual program, but it sounded interesting enough to try. This post is my adventures in formal specification and AI-implementations, and using them to implement a small twitter-like [sic].

## What even is this?

A specification is any document describing the expected behaviour of any system. A formal specification here just refers to a specification written in a way that can be used as a basis for mathematical proofs about it. We'll be using the proof assistant [Agda](https://wiki.portal.chalmers.se/agda/pmwiki.php).

Proof assistants are programming languages + tooling that rely on a correspondence between the language and its type system and some form of formal logic, often using dependent types and Curry-Howard-correspondence. Simply this means that you can encode your desired statement as a type and if you can provide of a value of that type, the statement must be true. Your basic logical building blocks exist in typical functional type systems:

AND (`∧`) is a struct/tuple, OR (`∨`) is a union/enum, IMPLICATION (`→`) is a function, the unit type is TRUE (`⊤`) and the empty type is FALSE (`⊥`).

The slightly more advanced THERE EXISTS (`∃`) and FORALL (`∀`) aren't a part of your normal type systems, but they are here in Agda, so we'll be using them.

All programs are proofs, it's just that most don't prove anything interesting. 42 is a proof that numbers exist.
The important detail is that our language doesn't really have escape hatches and all programs must terminate, so we can't just implement a proof of anything through infinite recursion.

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

Expand on:
```agda
∀ (...) →  ...
∃[ ... ] → ...
⊥
¬ x
records
```
</details>

## Formal semantics

Despite most people only really being familiar with the word through a dismissive "it's just semantics", semantics are really everything that matters and the saying is wrong. Operational semantics are the part of formal language specifications that describe their behaviour (as opposed to the surface syntax) and have two major strategies of how to write them: Big step and small step. Big step semantics take a bunch of preconditions and present the result. Small step semantics describe the relationship between each step or state of a program.

While a social media platform is not a programming language, we can still use a small step semantics to describe how our state is affected by each incoming request. This means that we want to describe a function from one state and an action received by a user to a new, possibly changed, state and a response, which in Agda is spelt as:

```agda
step : ∀ (state: State, command: Command) → State ∧ Response
```

(ignoring that there is no built-in, automatically imported `∧`-type. I usually alias `a × b = Σ a (_ → b)`.)

This function doesn't just tell us what steps are valid, however, it also says that all state, command pairs must have a resulting state and response, something we might not want, though in this case we do.

We could also represent it as a type generic over input and output values, with invalid steps being empty:

```agda
data Step : State → Command → State → Response → Set
```

This has a bit more flexibility up front but doesn't bring totality proofs by default and the error messages are a fair bit worse. We can handwave away how requirements are to be met in practice and it brings us the possibility to model divergent behaviour: when there are multiple valid outcomes of an event. (Think of threads, it's valid for any thread to continue next)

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
data Step : State → Command → State → Response → Set
  sucessful-post :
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

data Step : State → Command → State → Response → Set
  sucessful-post :
    ∀ (before after : State) →
    ∀ (p : Post) →
    p ∈ State.all-posts after →
    Step before (send-tweet p) after ok
```

There, now we've added a requirement that the tweet must also exist after it's been posted. But this is still too relaxed. We have said nothing about keeping all other tweets. And we have made the big mistake I made way too many times before I learned: we have bound ourselves too closely to a specific data structure. Doing this either forces our implementation to use it, in which case why are we writing a spec in Agda instead of just writing the entire program? or it makes us write a bunch of proofs that our final choice of data structures are equivalent with the ones we chose in the spec.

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
  sucessful-post :
    ∀ (before after : State) →
    ∀ (pid : PostId) →
    ∀ (p : Post) →
    Step.post-at before pid ≡ nothing →
    Step.post-at after pid  ≡ just p →
    (∀ pid' →
      pid ≢ pid' →
      Step.post-at before pid' ≡ Step.post-at after pid') →
    Step before (send-tweet p) after ok
```

Let's add authentication next. How to represent session tokens is an implementation detail, let's add a dependency on that existing.
We also need the status of a session token, and an account.

```agda
-- ## hide start
open import Agda.Builtin.Maybe                    using (Maybe)
open import Agda.Builtin.String                   using (String)

-- ## hide end
module FormalTwitter
  (PostId SessionId: Set) -- Added SessionId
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

Except we have now fallen down the second easy mistake to make! ∀-scoping. While a naïve reading might think this says forall session ids, if there's an active session there, that account must exist, what it actually says is forall sessionids, usernames and accounts, the session id must point at an active session for that username and that user might exist. That means that one session id must point to *all* accounts and that all accounts must exist.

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
  sucessful-post :
    ∀ (before after : State) →
    ∀ (pid : PostId) →
    ∀ (sid : SessionId) →
    ∀ (author: String) →
    State.session-at sid     ≡ active author → -- session exists check
    State.post-at before pid ≡ nothing →
    State.post-at after pid  ≡ just (post author text) →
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
      ∀ (sid username) →
      session-at sid ≡ active username →
      ∃[ account ] account-at username ≡ just account
    only-valid-post-authors :
      ∀ (pid post author) →
      post-at pid      ≡ just post →
      Post.author post ≡ author →
      ∃[ account ] account-at author ≡ just account
```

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
      ∀ (sid username) →
      session-at sid ≡ active username →
      ∃[ account ] account-at username ≡ just account
    only-valid-post-authors :
      ∀ (pid post author) →
      post-at pid      ≡ just post →
      Post.author post ≡ author →
      ∃[ account ] account-at author ≡ just account

-- ## hide end
    newest-first : List PostId

    only-valid-posts :
      ∀ (pid) →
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

data _∈_ (x : a) : List a → Set where
  here  : ∀ {xs}            → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

record State : Set where
  constructor state
  field
    post-at      : PostId              → Maybe Post
    account-at   : (username : String) → Maybe Account
    session-at   : SessionId           → SessionStatus
    newest-first : List PostId

    only-valid-sessions :
      ∀ (sid username) →
      session-at sid ≡ active username →
      ∃[ account ] account-at username ≡ just account
    only-valid-post-authors :
      ∀ (pid post author) →
      post-at pid      ≡ just post →
      Post.author post ≡ author →
      ∃[ account ] account-at author ≡ just account
    only-valid-posts :
      ∀ (pid) →
      pid ∈ newest-first →
      ∃[ post ] post-at pid ≡ just post

-- ## hide end
data Command : Set where
  send-tweet : Post            → Command
  get-tweet  : PostId          → Command
  signup     : String → String → Command
  login      : String → String → Command

data Response : Set where
  ok        :             Response
  tweet     : Post      → Response
  logged-in : SessionId → Response

data Step : State → Command → State → Response → Set where
  successful-get-post :
    ∀ {before p pid} →
    State.post-at pid ≡ just p →
    Step before (get-tweet pid) before (tweet p)

  successful-create-account :
    ∀ {before after username password} →
    State.account-at before username ≡ nothing →
    State.account-at after username  ≡ just (account password) →
    (∀ username' →
      username ≢ username' →
      State.account-at before username' ≡ State.account-at after username') →
    State.post-at before    ≡ State.post-at after →
    State.session-at before ≡ State.session-at after) →
    Step before (signup username password) after ok

  successful-login :
    ∀ {before after username password sid} →
    State.account-at before username ≡ account password →
    State.session-at before sid      ≡ unused →
    State.session-at after sid       ≡ active username →
    (∀ sid' →
      sid ≢ sid' →
      State.session-at before sid' ≡ State.session-at after sid') →
    State.account-at before ≡ State.account-at after →
    State.post-at before    ≡ State.post-at after) →
    Step before (login username password) after (logged-in sid)
```

Nothing new here, just more of the same.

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
      State.post-at before pid' ≡ State.post-at after pid'
      ∧ State.account-at before ≡ State.account-at after
      ∧ State.session-at before ≡ State.session-at after) →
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
      State.post-at before pid' ≡ State.post-at after pid'
      ∧ State.account-at before ≡ State.account-at after
      ∧ State.session-at before ≡ State.session-at after) →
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
      State.session-at before sid' ≡ State.session-at after sid'
    State.account-at before ≡ State.account-at after →
    State.post-at before    ≡ State.post-at after) →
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
  in after , ok , successful-post before after pid sid username text sid-is {!!} {!!} {!!}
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

Though unfortunately type inference breaks the with the ∃ and using unbounded infinite sets here isn't logically sound, so we'll have to fall back to an uglier version with Σ-types and lists.

```agda
-- ## hide start
open import Helpers                               using (_∈_)

-- ## hide end
CreateNew : Set → Set
CreateNew element =
  (us : List element) →
  Σ ((List element) × element) (λ { (us' , sid) → sid ∉ us
                                                  ∧ sid ∈ us'
                                                  ∧ (∀ {s} → s ∈ us → s ∈ us') })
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

open import Helpers                               using (_∧_; _∈_; _∉_)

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
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Helpers                               using (_∧_; _∈_)

-- ## hide end
module FormalTwitter
  (SessionId PostId : Set)
  (new-sid : CreateNew SessionId)
  (new-pid : CreateNew PostId)
  (_≟ₚ_  : DecidableEquality PostId)
  (_≟ₛᵢ_ : DecidableEquality SessionId)
  where
```

That allows us to finish the happy paths, though unfortunately the proofs end up being too big to be worth explaining here.

```agda
REDO THIS WITH THE OLD CreateNew TYPE
```

Which leads us back to the other issue: our spec not being total. Writing the totality proof
