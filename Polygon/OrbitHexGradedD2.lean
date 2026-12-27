import Polygon.OrbitHexGradedCheck

/-! Degree 2 signed reductions, grouped by the first variable. -/
namespace Polygon.Hexagon.Graded

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reps2 : List W := [[1,2],[3,4],[3,6],[5,6],[7,7],[7,8]]

private def cert20 : List Cert :=
  [.cancel [0] [0]]

private lemma checked20 : audit reps2 (block 1 0) cert20 = true := by decide +kernel

private def cert21 : List Cert :=
  [.keep]

private lemma checked21 : audit reps2 (block 1 1) cert21 = true := by decide +kernel

private def cert22 : List Cert :=
  []

private lemma checked22 : audit reps2 (block 1 2) cert22 = true := by decide +kernel

private def cert23 : List Cert :=
  [.keep,
   .keep]

private lemma checked23 : audit reps2 (block 1 3) cert23 = true := by decide +kernel

private def cert24 : List Cert :=
  [.mirror [3,6]]

private lemma checked24 : audit reps2 (block 1 4) cert24 = true := by decide +kernel

private def cert25 : List Cert :=
  [.keep]

private lemma checked25 : audit reps2 (block 1 5) cert25 = true := by decide +kernel

private def cert26 : List Cert :=
  []

private lemma checked26 : audit reps2 (block 1 6) cert26 = true := by decide +kernel

private def cert27 : List Cert :=
  [.keep,
   .keep]

private lemma checked27 : audit reps2 (block 1 7) cert27 = true := by decide +kernel

private def cert28 : List Cert :=
  [.mirror [7,7]]

private lemma checked28 : audit reps2 (block 1 8) cert28 = true := by decide +kernel

lemma checked2 (i : Var) : ∀ m ∈ block 1 i, ∃ c, check reps2 m c = true := by
  fin_cases i
  · exact audited checked20
  · exact audited checked21
  · exact audited checked22
  · exact audited checked23
  · exact audited checked24
  · exact audited checked25
  · exact audited checked26
  · exact audited checked27
  · exact audited checked28

def codes2 : Var → List Cert := ![cert20,cert21,cert22,cert23,cert24,cert25,cert26,cert27,cert28]

lemma audit2 (i : Var) : audit reps2 (block 1 i) (codes2 i) = true := by
  fin_cases i
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28

end Polygon.Hexagon.Graded

