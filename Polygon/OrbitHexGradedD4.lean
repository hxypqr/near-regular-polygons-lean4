import Polygon.OrbitHexGradedCheck

/-! Degree 4 signed reductions, grouped by the first variable. -/
namespace Polygon.Hexagon.Graded

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reps4 : List W := [[1,1,1,7],[1,1,1,8],[1,1,3,3],[1,1,3,5],[1,1,5,5],[1,4,4,7],[1,4,4,8],[1,4,6,7],[1,4,6,8],[1,6,6,7],[1,6,6,8],[3,6,7,7]]

private def cert40 : List Cert :=
  [.cancel [0] [0,0,0],
   .cancel [0] [0,1,2],
   .cancel [0] [0,3,4],
   .cancel [0] [0,3,6],
   .cancel [0] [0,4,5],
   .cancel [0] [0,5,6],
   .cancel [0] [0,7,7],
   .cancel [0] [0,7,8],
   .cancel [0] [0,8,8],
   .cancel [0] [1,1,4],
   .cancel [0] [1,1,6],
   .cancel [0] [1,3,7],
   .cancel [0] [1,3,8],
   .cancel [0] [1,5,7],
   .cancel [0] [1,5,8],
   .cancel [0] [2,2,3],
   .cancel [0] [2,2,5],
   .cancel [0] [2,4,7],
   .cancel [0] [2,4,8],
   .cancel [0] [2,6,7],
   .cancel [0] [2,6,8],
   .cancel [0] [3,3,3],
   .cancel [0] [3,3,5],
   .cancel [0] [3,5,5],
   .cancel [0] [4,4,4],
   .cancel [0] [4,4,6],
   .cancel [0] [4,6,6],
   .cancel [0] [5,5,5],
   .cancel [0] [6,6,6]]

private lemma checked40 : audit reps4 (block 3 0) cert40 = true := by decide +kernel

private def cert41 : List Cert :=
  [.keep,
   .keep,
   .cancel [1,2] [1,2],
   .keep,
   .keep,
   .keep,
   .cancel [1,2] [3,4],
   .cancel [1,2] [3,6],
   .cancel [1,2] [4,5],
   .cancel [1,2] [5,6],
   .cancel [1,2] [7,7],
   .cancel [1,2] [7,8],
   .cancel [1,2] [8,8],
   .keep,
   .keep,
   .keep,
   .keep,
   .keep,
   .keep]

private lemma checked41 : audit reps4 (block 3 1) cert41 = true := by decide +kernel

private def cert42 : List Cert :=
  [.mirror [1,1,1,8],
   .mirror [1,1,1,7],
   .mirror [1,1,3,3],
   .mirror [1,1,3,5],
   .mirror [1,1,5,5],
   .mirror [1,4,4,8],
   .mirror [1,4,4,7],
   .mirror [1,4,6,8],
   .mirror [1,4,6,7],
   .mirror [1,6,6,8],
   .mirror [1,6,6,7]]

private lemma checked42 : audit reps4 (block 3 2) cert42 = true := by decide +kernel

private def cert43 : List Cert :=
  [.cancel [3,4] [3,4],
   .cancel [3,4] [3,6],
   .triangle [3,6] [3,6] [3,4] [5,6] [4,5] [3,6],
   .cancel [3,4] [4,5],
   .cancel [3,4] [5,6],
   .cancel [3,4] [7,7],
   .cancel [3,4] [7,8],
   .cancel [3,4] [8,8],
   .cancel [5,6] [3,6],
   .keep,
   .cancel [7,8] [3,6],
   .flip [8,8] [3,6] [3,6,7,7]]

private lemma checked43 : audit reps4 (block 3 3) cert43 = true := by decide +kernel

private def cert44 : List Cert :=
  [.triangle [4,5] [4,5] [3,4] [5,6] [3,6] [4,5],
   .cancel [5,6] [4,5],
   .flip [4,5] [7,7] [3,6,7,7],
   .cancel [7,8] [4,5],
   .mirror [3,6,7,7]]

private lemma checked44 : audit reps4 (block 3 4) cert44 = true := by decide +kernel

private def cert45 : List Cert :=
  [.cancel [5,6] [5,6],
   .cancel [5,6] [7,7],
   .cancel [5,6] [7,8],
   .cancel [5,6] [8,8]]

private lemma checked45 : audit reps4 (block 3 5) cert45 = true := by decide +kernel

private def cert46 : List Cert :=
  []

private lemma checked46 : audit reps4 (block 3 6) cert46 = true := by decide +kernel

private def cert47 : List Cert :=
  [.triangle [7,7] [7,7] [7,8] [7,8] [8,8] [7,7],
   .cancel [7,8] [7,7],
   .cancel [7,8] [7,8],
   .cancel [7,8] [8,8]]

private lemma checked47 : audit reps4 (block 3 7) cert47 = true := by decide +kernel

private def cert48 : List Cert :=
  [.triangle [8,8] [8,8] [7,8] [7,8] [7,7] [8,8]]

private lemma checked48 : audit reps4 (block 3 8) cert48 = true := by decide +kernel

lemma checked4 (i : Var) : ∀ m ∈ block 3 i, ∃ c, check reps4 m c = true := by
  fin_cases i
  · exact audited checked40
  · exact audited checked41
  · exact audited checked42
  · exact audited checked43
  · exact audited checked44
  · exact audited checked45
  · exact audited checked46
  · exact audited checked47
  · exact audited checked48

def codes4 : Var → List Cert := ![cert40,cert41,cert42,cert43,cert44,cert45,cert46,cert47,cert48]

lemma audit4 (i : Var) : audit reps4 (block 3 i) (codes4 i) = true := by
  fin_cases i
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48

end Polygon.Hexagon.Graded

