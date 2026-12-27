import Polygon.OrbitHexGradedCheck

/-! Degree 1 signed reductions, grouped by the first variable. -/
namespace Polygon.Hexagon.Graded

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reps1 : List W := [[0]]

private def cert10 : List Cert :=
  [.keep]

private lemma checked10 : audit reps1 (block 0 0) cert10 = true := by decide +kernel

private def cert11 : List Cert :=
  []

private lemma checked11 : audit reps1 (block 0 1) cert11 = true := by decide +kernel

private def cert12 : List Cert :=
  []

private lemma checked12 : audit reps1 (block 0 2) cert12 = true := by decide +kernel

private def cert13 : List Cert :=
  []

private lemma checked13 : audit reps1 (block 0 3) cert13 = true := by decide +kernel

private def cert14 : List Cert :=
  []

private lemma checked14 : audit reps1 (block 0 4) cert14 = true := by decide +kernel

private def cert15 : List Cert :=
  []

private lemma checked15 : audit reps1 (block 0 5) cert15 = true := by decide +kernel

private def cert16 : List Cert :=
  []

private lemma checked16 : audit reps1 (block 0 6) cert16 = true := by decide +kernel

private def cert17 : List Cert :=
  []

private lemma checked17 : audit reps1 (block 0 7) cert17 = true := by decide +kernel

private def cert18 : List Cert :=
  []

private lemma checked18 : audit reps1 (block 0 8) cert18 = true := by decide +kernel

lemma checked1 (i : Var) : ∀ m ∈ block 0 i, ∃ c, check reps1 m c = true := by
  fin_cases i
  · exact audited checked10
  · exact audited checked11
  · exact audited checked12
  · exact audited checked13
  · exact audited checked14
  · exact audited checked15
  · exact audited checked16
  · exact audited checked17
  · exact audited checked18

def codes1 : Var → List Cert := ![cert10,cert11,cert12,cert13,cert14,cert15,cert16,cert17,cert18]

lemma audit1 (i : Var) : audit reps1 (block 0 i) (codes1 i) = true := by
  fin_cases i
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18

end Polygon.Hexagon.Graded

