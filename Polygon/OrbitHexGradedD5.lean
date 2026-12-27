import Polygon.OrbitHexGradedCheck

/-! Degree 5 signed reductions, grouped by the first variable. -/
namespace Polygon.Hexagon.Graded

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reps5 : List W := [[1,1,1,1,3],[1,1,1,1,5],[1,1,4,7,7],[1,1,6,7,7],[3,3,3,7,7],[3,3,5,7,7],[3,5,5,7,7],[5,5,5,7,7]]

private def cert50 : List Cert :=
  [.cancel [0] [0,0,0,0],
   .cancel [0] [0,0,1,2],
   .cancel [0] [0,0,3,4],
   .cancel [0] [0,0,3,6],
   .cancel [0] [0,0,4,5],
   .cancel [0] [0,0,5,6],
   .cancel [0] [0,0,7,7],
   .cancel [0] [0,0,7,8],
   .cancel [0] [0,0,8,8],
   .cancel [0] [0,1,1,4],
   .cancel [0] [0,1,1,6],
   .cancel [0] [0,1,3,7],
   .cancel [0] [0,1,3,8],
   .cancel [0] [0,1,5,7],
   .cancel [0] [0,1,5,8],
   .cancel [0] [0,2,2,3],
   .cancel [0] [0,2,2,5],
   .cancel [0] [0,2,4,7],
   .cancel [0] [0,2,4,8],
   .cancel [0] [0,2,6,7],
   .cancel [0] [0,2,6,8],
   .cancel [0] [0,3,3,3],
   .cancel [0] [0,3,3,5],
   .cancel [0] [0,3,5,5],
   .cancel [0] [0,4,4,4],
   .cancel [0] [0,4,4,6],
   .cancel [0] [0,4,6,6],
   .cancel [0] [0,5,5,5],
   .cancel [0] [0,6,6,6],
   .cancel [0] [1,1,1,7],
   .cancel [0] [1,1,1,8],
   .cancel [0] [1,1,2,2],
   .cancel [0] [1,1,3,3],
   .cancel [0] [1,1,3,5],
   .cancel [0] [1,1,5,5],
   .cancel [0] [1,2,3,4],
   .cancel [0] [1,2,3,6],
   .cancel [0] [1,2,4,5],
   .cancel [0] [1,2,5,6],
   .cancel [0] [1,2,7,7],
   .cancel [0] [1,2,7,8],
   .cancel [0] [1,2,8,8],
   .cancel [0] [1,4,4,7],
   .cancel [0] [1,4,4,8],
   .cancel [0] [1,4,6,7],
   .cancel [0] [1,4,6,8],
   .cancel [0] [1,6,6,7],
   .cancel [0] [1,6,6,8],
   .cancel [0] [2,2,2,7],
   .cancel [0] [2,2,2,8],
   .cancel [0] [2,2,4,4],
   .cancel [0] [2,2,4,6],
   .cancel [0] [2,2,6,6],
   .cancel [0] [2,3,3,7],
   .cancel [0] [2,3,3,8],
   .cancel [0] [2,3,5,7],
   .cancel [0] [2,3,5,8],
   .cancel [0] [2,5,5,7],
   .cancel [0] [2,5,5,8],
   .cancel [0] [3,3,4,4],
   .cancel [0] [3,3,4,6],
   .cancel [0] [3,3,6,6],
   .cancel [0] [3,4,4,5],
   .cancel [0] [3,4,5,6],
   .cancel [0] [3,4,7,7],
   .cancel [0] [3,4,7,8],
   .cancel [0] [3,4,8,8],
   .cancel [0] [3,5,6,6],
   .cancel [0] [3,6,7,7],
   .cancel [0] [3,6,7,8],
   .cancel [0] [3,6,8,8],
   .cancel [0] [4,4,5,5],
   .cancel [0] [4,5,5,6],
   .cancel [0] [4,5,7,7],
   .cancel [0] [4,5,7,8],
   .cancel [0] [4,5,8,8],
   .cancel [0] [5,5,6,6],
   .cancel [0] [5,6,7,7],
   .cancel [0] [5,6,7,8],
   .cancel [0] [5,6,8,8],
   .cancel [0] [7,7,7,7],
   .cancel [0] [7,7,7,8],
   .cancel [0] [7,7,8,8],
   .cancel [0] [7,8,8,8],
   .cancel [0] [8,8,8,8]]

private lemma checked50 : audit reps5 (block 4 0) cert50 = true := by decide +kernel

private def cert51 : List Cert :=
  [.keep,
   .keep,
   .cancel [1,2] [1,1,4],
   .cancel [1,2] [1,1,6],
   .cancel [1,2] [1,3,7],
   .cancel [1,2] [1,3,8],
   .cancel [1,2] [1,5,7],
   .cancel [1,2] [1,5,8],
   .cancel [3,4] [1,1,4],
   .cancel [3,4] [1,1,6],
   .triangle [1,1,6] [3,6] [2,2,3] [5,6] [4,5] [1,1,6],
   .triangle [1,1,4] [4,5] [3,4] [2,2,5] [2,2,3] [4,5],
   .cancel [5,6] [1,1,4],
   .keep,
   .cancel [7,8] [1,1,4],
   .flip [8,8] [1,1,4] [1,1,4,7,7],
   .cancel [5,6] [1,1,6],
   .keep,
   .cancel [7,8] [1,1,6],
   .flip [8,8] [1,1,6] [1,1,6,7,7],
   .cancel [1,2] [2,2,3],
   .cancel [1,2] [2,2,5],
   .cancel [1,2] [2,4,7],
   .cancel [1,2] [2,4,8],
   .cancel [1,2] [2,6,7],
   .cancel [1,2] [2,6,8],
   .cancel [1,2] [3,3,3],
   .cancel [1,2] [3,3,5],
   .cancel [1,2] [3,5,5],
   .cancel [1,2] [4,4,4],
   .cancel [1,2] [4,4,6],
   .cancel [1,2] [4,6,6],
   .cancel [1,2] [5,5,5],
   .cancel [1,2] [6,6,6],
   .cancel [3,4] [1,3,7],
   .cancel [3,4] [1,3,8],
   .triangle [3,6] [1,3,7] [3,4] [1,5,7] [4,5] [1,3,7],
   .triangle [3,6] [1,3,8] [3,4] [1,5,8] [4,5] [1,3,8],
   .cancel [3,4] [1,5,7],
   .cancel [3,4] [1,5,8],
   .cancel [5,6] [1,3,7],
   .cancel [5,6] [1,3,8],
   .triangle [1,3,7] [7,7] [2,4,7] [7,8] [8,8] [1,3,7],
   .cancel [7,8] [1,3,7],
   .cancel [7,8] [1,3,8],
   .triangle [1,3,8] [8,8] [2,4,8] [7,8] [7,7] [1,3,8],
   .triangle [4,5] [1,5,7] [5,6] [1,3,7] [3,6] [1,5,7],
   .triangle [4,5] [1,5,8] [5,6] [1,3,8] [3,6] [1,5,8],
   .cancel [5,6] [1,5,7],
   .cancel [5,6] [1,5,8],
   .triangle [1,5,7] [7,7] [2,6,7] [7,8] [8,8] [1,5,7],
   .cancel [7,8] [1,5,7],
   .cancel [7,8] [1,5,8],
   .triangle [1,5,8] [8,8] [2,6,8] [7,8] [7,7] [1,5,8]]

private lemma checked51 : audit reps5 (block 4 1) cert51 = true := by decide +kernel

private def cert52 : List Cert :=
  [.mirror [1,1,1,1,3],
   .mirror [1,1,1,1,5],
   .cancel [3,4] [2,2,3],
   .triangle [2,2,3] [3,6] [3,4] [1,1,6] [1,1,4] [3,6],
   .cancel [3,4] [2,2,5],
   .cancel [5,6] [2,2,3],
   .flip [2,2,3] [7,7] [1,1,4,7,7],
   .cancel [7,8] [2,2,3],
   .mirror [1,1,4,7,7],
   .triangle [2,2,5] [4,5] [1,1,4] [5,6] [3,6] [2,2,5],
   .cancel [5,6] [2,2,5],
   .flip [2,2,5] [7,7] [1,1,6,7,7],
   .cancel [7,8] [2,2,5],
   .mirror [1,1,6,7,7],
   .cancel [3,4] [2,4,7],
   .cancel [3,4] [2,4,8],
   .cancel [3,4] [2,6,7],
   .cancel [3,4] [2,6,8],
   .triangle [3,6] [2,6,7] [5,6] [2,4,7] [4,5] [2,6,7],
   .triangle [3,6] [2,6,8] [5,6] [2,4,8] [4,5] [2,6,8],
   .triangle [4,5] [2,4,7] [3,4] [2,6,7] [3,6] [2,4,7],
   .triangle [4,5] [2,4,8] [3,4] [2,6,8] [3,6] [2,4,8],
   .cancel [5,6] [2,4,7],
   .cancel [5,6] [2,4,8],
   .triangle [2,4,7] [7,7] [1,3,7] [7,8] [8,8] [2,4,7],
   .cancel [7,8] [2,4,7],
   .cancel [7,8] [2,4,8],
   .triangle [2,4,8] [8,8] [1,3,8] [7,8] [7,7] [2,4,8],
   .cancel [5,6] [2,6,7],
   .cancel [5,6] [2,6,8],
   .triangle [2,6,7] [7,7] [1,5,7] [7,8] [8,8] [2,6,7],
   .cancel [7,8] [2,6,7],
   .cancel [7,8] [2,6,8],
   .triangle [2,6,8] [8,8] [1,5,8] [7,8] [7,7] [2,6,8]]

private lemma checked52 : audit reps5 (block 4 2) cert52 = true := by decide +kernel

private def cert53 : List Cert :=
  [.cancel [3,4] [3,3,3],
   .triangle [3,3,3] [3,6] [3,4] [4,4,6] [4,4,4] [3,6],
   .cancel [3,4] [3,3,5],
   .cancel [5,6] [3,3,3],
   .keep,
   .cancel [7,8] [3,3,3],
   .flip [8,8] [3,3,3] [3,3,3,7,7],
   .cancel [3,4] [3,5,5],
   .cancel [5,6] [3,3,5],
   .keep,
   .cancel [7,8] [3,3,5],
   .flip [8,8] [3,3,5] [3,3,5,7,7],
   .cancel [3,4] [4,4,4],
   .cancel [3,4] [4,4,6],
   .cancel [3,4] [4,6,6],
   .cancel [3,4] [5,5,5],
   .cancel [3,4] [6,6,6],
   .cancel [5,6] [3,5,5],
   .keep,
   .cancel [7,8] [3,5,5],
   .flip [8,8] [3,5,5] [3,5,5,7,7],
   .triangle [3,6] [6,6,6] [5,6] [4,6,6] [4,5] [6,6,6]]

private lemma checked53 : audit reps5 (block 4 3) cert53 = true := by decide +kernel

private def cert54 : List Cert :=
  [.triangle [4,4,4] [4,5] [3,4] [3,3,5] [3,3,3] [4,5],
   .cancel [5,6] [4,4,4],
   .flip [4,4,4] [7,7] [3,3,3,7,7],
   .cancel [7,8] [4,4,4],
   .mirror [3,3,3,7,7],
   .cancel [5,6] [4,4,6],
   .flip [4,4,6] [7,7] [3,3,5,7,7],
   .cancel [7,8] [4,4,6],
   .mirror [3,3,5,7,7],
   .triangle [4,5] [5,5,5] [3,5,5] [5,6] [6,6,6] [4,5],
   .cancel [5,6] [4,6,6],
   .flip [4,6,6] [7,7] [3,5,5,7,7],
   .cancel [7,8] [4,6,6],
   .mirror [3,5,5,7,7]]

private lemma checked54 : audit reps5 (block 4 4) cert54 = true := by decide +kernel

private def cert55 : List Cert :=
  [.cancel [5,6] [5,5,5],
   .keep,
   .cancel [7,8] [5,5,5],
   .flip [8,8] [5,5,5] [5,5,5,7,7],
   .cancel [5,6] [6,6,6]]

private lemma checked55 : audit reps5 (block 4 5) cert55 = true := by decide +kernel

private def cert56 : List Cert :=
  [.flip [6,6,6] [7,7] [5,5,5,7,7],
   .cancel [7,8] [6,6,6],
   .mirror [5,5,5,7,7]]

private lemma checked56 : audit reps5 (block 4 6) cert56 = true := by decide +kernel

private def cert57 : List Cert :=
  []

private lemma checked57 : audit reps5 (block 4 7) cert57 = true := by decide +kernel

private def cert58 : List Cert :=
  []

private lemma checked58 : audit reps5 (block 4 8) cert58 = true := by decide +kernel

lemma checked5 (i : Var) : ∀ m ∈ block 4 i, ∃ c, check reps5 m c = true := by
  fin_cases i
  · exact audited checked50
  · exact audited checked51
  · exact audited checked52
  · exact audited checked53
  · exact audited checked54
  · exact audited checked55
  · exact audited checked56
  · exact audited checked57
  · exact audited checked58

def codes5 : Var → List Cert := ![cert50,cert51,cert52,cert53,cert54,cert55,cert56,cert57,cert58]

lemma audit5 (i : Var) : audit reps5 (block 4 i) (codes5 i) = true := by
  fin_cases i
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58

end Polygon.Hexagon.Graded

