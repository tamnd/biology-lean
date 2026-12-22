import Mathlib
import Physlib.Units.Dimension
import Biology.G2.Basic
import Biology.L1.Basic
import Biology.Exercises.G1.Ch04Mendel

/-!
# A file that checkimports must reject

G1 imports the whole of Mathlib, a library that is not a dependency, the volume G2 that needs G1,
the volume L1 that G1 does not require, and an exercise file. Each import breaks a rule, so
`checkimports` reports five problems.
-/
