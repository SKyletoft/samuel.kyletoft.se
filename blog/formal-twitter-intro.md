# My Adventures In Formal Specification - Introduction

Samuel Kyletoft -- [samuel@kyletoft.se](mailto:samuel@kyletoft.se) -- 21st December 2026 -- [Plaintext available](https://samuel.kyletoft.se/blog/formal-twitter-intro.md)

Back in June, I was toying with implementing a lisp dialect, but ended up too confused about my intended semantics around macros. I started looking at actually applying what I had supposedly learnt back in my programming language theory and logic classes, before getting distracted over midsummer and dropping it.

Then, later in the summer, I stumbled upon a series of [YouTube videos](https://www.youtube.com/@lambdaxdotone/videos) arguing that we should formalise our core algebras to prevent AI from straying too far from our intended system design. I was interested, but unconvinced and not fully understanding exactly what this meant in practice. I did some more reading but ultimately dropped it.

Then, in early October, I found myself at [Goatmire](https://2026.goatmire.com/) listening to a talk about writing your specs in checkable Elixir. I just remember thinking about how this had already been shown to be pointless without much stronger types, and impractical to do even then, at least in the pre-AI age.

Two weeks after that, while procrastinating other work, I decided to reevaluate it. If the industry was changing anyway, why not try to be more formal about it? Let's try to write a formal spec for a Twitter clone, prove some aspects that matter about it, and then hand it off to a small AI model and see what it could do. This series of articles documents my learnings. First, an article on how I wrote the spec and what I learned from there, and then a second post on how implementing it went.

The topic has become really trendy since I started writing this (I'm a slow and terrible writer), but I think there's some value in finishing it anyway. Especially since everyone is seemingly forgetting that a spec that isn't independent of the implementation is most often just a tautology or compile-time evaluation of unit tests.

[Writing the Spec](https://samuel.kyletoft.se/blog/formal-twitter.html)

[Vibing the Implementation]
