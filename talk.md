# Math 2.0

## slide
- talk about Scott Aaronson's blog post [HOLY SHIT HOLY SHIT HOLY SHIT HOLY SHIT](https://scottaaronson.blog/?p=10379)
- show the title via [screenshot](./images/scottaaronson_title.png)
- show that he thinks a Lean certificate is strong proof via [screenshot](./images/scottaaronson_quote.png)

## slide
- show a timeline of major math discoveries found via the combination of Agents and Lean including
  - Navier Stokes
  - Mathpocalypse (OpenAI's massive paper dump)
  - Exponential Time Hypothesis
  - Riemann Hypothesis
  - VP vs. VNP

# Lean

## slide
- show a simple Lean theorem, probably "if two positive reals are multiplied the result is also positive"
- use it to explain that a theorem consists of three "sections": the assumptions/hypothesis, the claim, the proof
- don't show the proof though; I don't want to show any proofs
  because writing these manually is tedious and I would like to convice the audience to use Agents for that

## slide
- show to "quirks" of Lean:
  - calling a function can be done without brackets: `f(x)` is equivalent to `f x`
  - defining a function with two arguments is done via `A \to B \to C` instead of `A \times B \to C`

## slide
- demonstrate that custom definitions can be created and that they can be used in a theorem statement
  - show simple Lean code of a definition and a corresponding Lean theorem that makes use of it
  - make use of the "quirky" function calling notation to get the audience used to it

## slide
- a side-by-side slide with two workflows:
  - the Lean workflow:
    - human writes definitions and theorem statements
    - agent proves them by repeatedly generating proof code, calling the Lean compiler, adapting the proof code, and so on, until there are no more compilation errors
  - the "normal" software development workflow:
    - human describes requirements and features
    - agent implements them (for example in C++) by repeatedly generating C++ code, calling the C++ compiler, adapting the C++ code, and so on, until there are no more compilation errors
- but now comes the big difference:
  - in Lean, compilation is the end product: once the code compiles, we're done
  - in C++, compilation produces the actual software which then needs to be tested
  - there are many different software applications so the testing part is different every time
  - by contrast, no matter the mathematical field, the Lean workflow is always the same closed loop

# GMM Estimator

## slide
- tell the story of the GMM estimator:
  - the observation model is y = A h + n
  - the channel is assumed to be distributed according to a PDF fh
  - if we knew fh, we could compute optimal channel estimates by means of the CME
  - however, fh is not known
  - main idea: approximate fh by means of a GMM fhK making use of channel measurements (training data)
  - use the CME formula based on fhK as a approximation for the CME based on fh
  - the convergence theorem in the paper [Koller, Fesl, Turan, Utschick] proves that this makes sense and is justified

## slide
- show the helper lemma that is used in the convergence theorem proof
- explain what it says
- explain that the explicit upper bound on the integral is not needed but instead all we care about is that the integral is finite
- however, this leads to a pitfall: using the integral in the statement that the integral is finite already assumes that the integral exists
- the correct theorem statement therefore is to say that the function h \to \| h \| f_n(y - Ah) is integrable

## slide
- show what this lemma looks like in Lean
- this in particular explains:
  - how to write a matrix in Lean
  - how to say that it is invertible
  - how to say that it is positive definite

## slide
- show the actual GMM convergence theorem

## slide
- show what this theorem looks like in Lean
- this is the `main_theorem` in [Main.lean](./Main.lean)

# New Result

## slide
- so far, natural language has been translated to Lean
- as a fun little exercise, show the new generalized theorem `cme_uniform_balls_R`
- ask the audience to translate it to natural language
- explain the two challenges:
  - the channel density needs to have finite first moment
    - this is not a real restriction for physical system though
  - GMMs need to converge in the weighted L1 sense
    - this is not a problem though thanks to the second new result: `gmm_density_weighted_L1`

## slide
- thanks and link to Github repository
