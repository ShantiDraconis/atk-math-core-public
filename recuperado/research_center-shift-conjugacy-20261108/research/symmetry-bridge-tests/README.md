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
- translating by b - a intertwines reflection about Re(z) = a with reflection
  about Re(z) = b, and maps their fixed loci exactly;
- the centers c = 1/2 and c = 1 are conjugate by a translation of 1/2;
- centering turns the reflection into w ↦ -conj(w);
- zeros are mirrored if the functional equation and conjugation law are
  explicitly assumed;
- a coordinate shift alone does not identify zeros of unrelated functions;
- symmetry alone does not force points onto the fixed locus;
- Boolean complementation has no fixed Boolean state.

This proves a coordinate conjugacy between two reflection maps. It does not
identify zeta zeros with elliptic-curve L-function zeros or prove any Millennium
conjecture.
