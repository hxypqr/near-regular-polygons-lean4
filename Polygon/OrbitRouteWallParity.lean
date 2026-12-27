import Polygon.OrbitWordParamConeJetSupportsSymbol
import Polygon.OrbitRouteBearingWall

/-! # Odd reflection of the full tested sector response

Both the finite image sum and the diffracted tail have this parity,
before the frequency integration or any asymptotic truncation. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Wall
open Real CornerRate CornerRate.Sector CornerRate.Angle.Sommerfeld Cone
open Hexagon.Packet
variable {d : ℝ}

def turnBack (d : ℝ) (e : Bool) (ψ : ℝ) := if e then 2*d-ψ else -ψ

lemma kernel_turn (hd : 0 < d) (e : Bool) (ψ v : ℝ) :
    Cone.kernel (d,turnBack d e ψ) v = Cone.kernel (d,ψ) v := by
  have hh := kernel_reverse d ψ 0 hd e v
  cases e
  · simpa [turnBack,signedAngle] using hh
  simpa [turnBack,signedAngle,show d-ψ+d = 2*d-ψ by ring] using hh

lemma emitted_turn (hd : 0 < d) (e : Bool) (ψ r s t : ℝ) :
    emitted d (turnBack d e ψ) r s t = emitted d ψ r s t := by
  have he : (fun v => Cone.sample ((d,turnBack d e ψ),(r,s),v)) =
      (fun v => Cone.sample ((d,ψ),(r,s),v)) := by
    funext v u
    rw [Cone.sample,Cone.sample,kernel_turn hd]
  rw [emitted,he,emitted]

lemma primary_sum (hd : 0 < d) (ψ r s t : ℝ) :
    primary d ψ r s t = ∑' j : ℤ, if |imageAngle d ψ j| < π then
      geometricWave (imageDistance r s (imageAngle d ψ j)) t else 0 := by
  symm
  refine tsum_eq_sum (s := Angle.Geometric.sheets (π/d) (π*ψ/d)) ?_
  intro j hj
  exact if_neg (fun h => hj (image_angle_mem hd h))

lemma primary_turn (hd : 0 < d) (e : Bool) (ψ r s t : ℝ) :
    primary d (turnBack d e ψ) r s t = primary d ψ r s t := by
  let c : ℤ := if e then -1 else 0
  let E : ℤ ≃ ℤ := ⟨fun j => c-j,fun j => c-j,fun j => by simp,fun j => by simp⟩
  have he (j : ℤ) : imageAngle d (turnBack d e ψ) (E j) = -imageAngle d ψ j := by
    rw [imageAngle_eq hd,imageAngle_eq hd,show E j = c-j by rfl]
    cases e <;> simp [turnBack,c] <;> ring
  rw [primary_sum hd,primary_sum hd,←E.tsum_eq]
  exact tsum_congr fun j => by rw [he,abs_neg,imageDistance,cos_neg,imageDistance]

lemma retarded_turn (hd : 0 < d) (e : Bool) (ψ r s : ℝ) :
    retarded d (turnBack d e ψ) r s = retarded d ψ r s := by
  funext t
  simp only [retarded,diffractiveWave,primary_turn hd,emitted_turn hd]

def response (W : Slab) (d ψ r s h p t : ℝ) :=
  W.lagged ((d,ψ),r,s) h p t

lemma response_turn (hd : 0 < d) (W : Slab) (e : Bool) (ψ r s h p t : ℝ) :
    response W d (turnBack d e ψ) r s h p t = response W d ψ r s h p t := by
  simp only [response,Slab.lagged,retarded_turn hd]

def pair (W : Slab) (d α β r s h p t : ℝ) :=
  response W d (α-β) r s h p t - response W d (α+β) r s h p t

lemma pair_left (hd : 0 < d) (W : Slab) (e : Bool) (α β r s h p t : ℝ) :
    pair W d (turnBack d e α) β r s h p t = -pair W d α β r s h p t := by
  have he : turnBack d e α - β = turnBack d e (α+β) := by unfold turnBack;split <;> ring
  have hf : turnBack d e α + β = turnBack d e (α-β) := by unfold turnBack;split <;> ring
  rw [pair,pair,he,hf,response_turn hd,response_turn hd,neg_sub]

lemma pair_right (hd : 0 < d) (W : Slab) (e : Bool) (α β r s h p t : ℝ) :
    pair W d α (turnBack d e β) r s h p t = -pair W d α β r s h p t := by
  have he : α - turnBack d e β = turnBack d false (turnBack d e (α+β)) := by
    cases e <;> simp [turnBack]
    all_goals ring
  have hf : α + turnBack d e β = turnBack d e (turnBack d false (α-β)) := by
    cases e <;> simp [turnBack]
    all_goals ring
  rw [pair,pair,he,hf,response_turn hd,response_turn hd,response_turn hd,response_turn hd,neg_sub]

end Polygon.Transfer.NormalForm.Sectors.Wall
