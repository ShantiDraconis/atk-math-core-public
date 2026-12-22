# Symmetry bridge tests

This standalone Lean package tests the algebra behind a proposed common midpoint
state called Nanã. It does not assert that the Millennium Problems share a
mathematical symmetry and does not prove any of their conjectures.

From this directory, run:

    lake update
    lake exe cache get
    lake env lean SymmetryBridgeTests.lean

The tests establish:
- reflection about any vertical line Re(z) = c is an involution;
- its fixed locus is exactly Re(z) = c;
- centering turns the reflection into w ↦ -conj(w);
- zeros are mirrored if the functional equation and conjugation law are
  explicitly assumed;
- symmetry alone does not force points onto the fixed locus;
- Boolean complementation has no fixed Boolean state.

The cases c = 1/2 and c = 1 are separate analytic centers. They are not a
proved bridge between the Riemann and BSD problems.
