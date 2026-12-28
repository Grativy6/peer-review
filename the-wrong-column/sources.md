# The text and the test

[Review](README.md) · [Derivation](proof.md)

## The 1843 printing

L. F. Menabrea, *Sketch of the Analytical Engine Invented by Charles Babbage, Esq.*, translated with notes by A.A.L. (Ada Lovelace), in *Scientific Memoirs*, vol. 3 (1843), pp. 666–731. Our reading concerns Lovelace’s Note G. The page numbers below are printed pages. The linked scan places the foldout before the end.

- [The diagram](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=59) identifies the result columns and the instruction to repeat a group of operations. The illustrated case computes the fourth number.
- [Page 726](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=63), equations (8) and (9), gives the coefficients, sets the final coefficient to one and explains how preceding numbers supply the next calculation.
- [Page 727](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=64) identifies the next required input, explains reuse and mentions decimal fractions. It also says the signs of the Bernoulli values have been left out of the illustration.
- [Page 728](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=65), near the foot, describes repeating operations 13–20 and then changing the source at operation 21. The printed subscript on the coefficient in that sentence is 7. We checked the scan and the [Project Gutenberg transcription](https://www.gutenberg.org/files/75107/75107-src/75107-src.htm) against each other.
- [Pages 729–730](https://www.hist-math.fr/textes/Lovelace1843_SketchAnalytical.pdf#page=66) give the accumulator after the repeat, the destination V24 and the rule that advances operand and result columns. They support the reading with subscript 5.

This is a narrow check of that subscript and a test of the recurrence it describes. We do not claim a faithful execution of the diagram as printed.

## Prior readers

[Rainer Glaschick, *Ada Lovelace’ Calculation of Bernoulli’s Numbers*](https://rclab.de/_media/analyticalengine/aal_noteg_glaschick_v1.1.pdf), dated 11 September 2016 in the PDF, examines a runnable reconstruction. See [pp. 13–14](https://rclab.de/_media/analyticalengine/aal_noteg_glaschick_v1.1.pdf#page=13) for the two numbering conventions and [p. 17](https://rclab.de/_media/analyticalengine/aal_noteg_glaschick_v1.1.pdf#page=17) for the pairing of the repeated coefficient with V23 and the final signed result. This is prior support for reading the term as $A_5 B_5$.

[Greg Alt, *Lovelace’s Program, Part 10 · The Typos and Bugs*](https://pairdebuggingwithlovelace.hashnode.dev/lovelaces-program-part-10-the-typos-and-bugs), 14 October 2024, distinguishes printed annotations from changes that affect a reconstructed program. His discussion includes the operand order at operation 4, the sign at operation 24 and advancing addresses. We start from the signed recurrence to keep those questions separate.

## What this review adds to the comparison

We deliberately substitute V22 for the last V24 read during the next calculation. We then change storage precision, allow both adjacent choices and perturb a single cell. The signed errors, sharp advantage and response intervals belong to this experiment. We make no priority claim. No part of the historical text is evidence that Lovelace made this particular substitution.

