import Polygon.OrbitHexGradedCheck

/-! Degree 3 signed reductions, grouped by the first variable. -/
namespace Polygon.Hexagon.Graded

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reps3 : List W := [[1,1,4],[1,1,6],[1,3,7],[1,3,8],[1,5,7],[1,5,8],[3,3,3],[3,3,5],[3,5,5],[5,5,5]]

private def cert30 : List Cert :=
  [.cancel [0] [0,0],
   .cancel [0] [1,2],
   .cancel [0] [3,4],
   .cancel [0] [3,6],
   .cancel [0] [4,5],
   .cancel [0] [5,6],
   .cancel [0] [7,7],
   .cancel [0] [7,8],
   .cancel [0] [8,8]]

private lemma checked30 : audit reps3 (block 2 0) cert30 = true := by decide +kernel

private def cert31 : List Cert :=
  [.keep,
   .keep,
   .keep,
   .keep,
   .keep,
   .keep]

private lemma checked31 : audit reps3 (block 2 1) cert31 = true := by decide +kernel

private def cert32 : List Cert :=
  [.mirror [1,1,4],
   .mirror [1,1,6],
   .mirror [1,3,8],
   .mirror [1,3,7],
   .mirror [1,5,8],
   .mirror [1,5,7]]

private lemma checked32 : audit reps3 (block 2 2) cert32 = true := by decide +kernel

private def cert33 : List Cert :=
  [.keep,
   .keep,
   .keep]

private lemma checked33 : audit reps3 (block 2 3) cert33 = true := by decide +kernel

private def cert34 : List Cert :=
  [.mirror [3,3,3],
   .mirror [3,3,5],
   .mirror [3,5,5]]

private lemma checked34 : audit reps3 (block 2 4) cert34 = true := by decide +kernel

private def cert35 : List Cert :=
  [.keep]

private lemma checked35 : audit reps3 (block 2 5) cert35 = true := by decide +kernel

private def cert36 : List Cert :=
  [.mirror [5,5,5]]

private lemma checked36 : audit reps3 (block 2 6) cert36 = true := by decide +kernel

private def cert37 : List Cert :=
  []

private lemma checked37 : audit reps3 (block 2 7) cert37 = true := by decide +kernel

private def cert38 : List Cert :=
  []

private lemma checked38 : audit reps3 (block 2 8) cert38 = true := by decide +kernel

lemma checked3 (i : Var) : ∀ m ∈ block 2 i, ∃ c, check reps3 m c = true := by
  fin_cases i
  · exact audited checked30
  · exact audited checked31
  · exact audited checked32
  · exact audited checked33
  · exact audited checked34
  · exact audited checked35
  · exact audited checked36
  · exact audited checked37
  · exact audited checked38

def codes3 : Var → List Cert := ![cert30,cert31,cert32,cert33,cert34,cert35,cert36,cert37,cert38]

lemma audit3 (i : Var) : audit reps3 (block 2 i) (codes3 i) = true := by
  fin_cases i
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38

end Polygon.Hexagon.Graded

