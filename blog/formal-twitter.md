# Formal Twitter: My adventures in formal specification

There has been a lot of talk about AI in coding over the past year and while it can do a lot of impressive things, the one thing it can never do in our current systems is establish trust or understanding in the human asking for the work to be done.
One proposed solution is to give the AI much more rigorous formal specifications. It's still a step short of formal verification of the actual program, but it sounded interesting enough to try. This post is my adventures in formal specification and AI-implementations, and using them to implement a small twitter-like.

## What even is this?

A specification is any document describing the expected behaviour of any system. A formal specification here just refers to a specification written in a way that can be used as a basis for mathematical proofs about it. We'll be using the proof assistant [Agda](https://wiki.portal.chalmers.se/agda/pmwiki.php).

Proof assistants are programming languages + tooling that rely on a correspondence between the language and its type system and some form of formal logic, often using dependent types and Curry-Howard-correspondence. Simply this means that you can encode your desired statement as a type and if you can provide of a value of that type, the statement must be true. Your basic logical connectives exist in typical functional type systems:

AND is a struct/tuple, OR is a union/enum, IMPLICATION is a function, the unit type is TRUE and the empty type is FALSE.

All programs are proofs, it's just that most don't prove anything interesting. 42 is a proof that numbers exist.
The important detail is that our language doesn't really have escape hatches and all programs must terminate, so we can't just implement a proof of anything through infinite recursion.

The goal here is then to write an Agda program that describes our desired behaviour and to then write some proofs about it to show that our specification leads to what we expect.

## Formal semantics

Despite most people only really being familiar with the word through a dismissive "it's just semantics", semantics are really everything that matters and the saying is wrong. Formal semantics are the part of formal language specifications that describe their behaviour (as opposed to the surface syntax) and have two major strategies of how to write them: Big step and small step. Big step semantics take a bunch of preconditions and present the result. Small step semantics describe the relationship between each step or state of a program.

While a social media platform is not a programming language, we can still use a small step semantics to describe how our state is affected by each incoming request. This means that we want to describe a function from one state and an action received by a user to a new, possibly changed, state and a response, which in Agda is spelt as:

```agda
step : ∀ (state: State, command: Command) → State ∧ Response
```

(ignoring that there is no builtin, automatically imported `∧`-type. I usually alias `a × b = Σ a (_ → b)`.)

This function doesn't just tell us what steps are valid, however, it also says that all state, command pairs must have a resulting state and response, something we might not want, though in this case we do.

We could also represent it as a type generic over input and output values, with invalid steps being empty:

```agda
data Step : State → Command → State → Response → Set
```

This has a bit more flexibility up front but doesn't bring totality proofs by default and the error messages are a fair bit worse.

How do we then describe anything happening?

Let's start with describing the action of sending out a tweet. First we need to actually define our State, Command and Response types:

```agda
Post : Set
Post = String

data Command : Set where
  send-tweet : Post → Command

data State : Set where
  state : List Post

data Response : Set where
  ok : Response
```
