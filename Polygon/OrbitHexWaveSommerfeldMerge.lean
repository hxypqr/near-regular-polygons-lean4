import Polygon.OrbitHexWaveSommerfeldFamily

/-! Exact fusion at the level of spectral multipliers. Repeating an
outer filter raises its multiplier to a power. An inner filter supported
in its plateau absorbs every positive power of the outer filter. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Transfer Tail
open scoped ContDiff

variable {C D E : Cutoff}

/-- The filter with multiplier χ^(r+1), with the stationary phase
factor removed only once. -/
def boost (D : Cutoff) (r : ℕ) : Cutoff := by
  let w := fun x => D.band.weight x * D.chi 3 x ^ r
  have hp (x : ℝ) (hx : w x ≠ 0) : 0 < x :=
    D.band.positive_freq x (left_ne_zero_of_mul hx)
  have hr : Continuous (fun t : ℝ => t ^ ((↑(3:ℕ):ℝ)/2)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by positivity))
  have hc : Continuous (D.chi 3) := D.band.continuous.mul hr
  have hw (x : ℝ) : 0 ≤ w x := by
    by_cases hx : w x = 0
    · exact hx.ge
    exact mul_nonneg (D.band.nonneg _) (pow_nonneg
      (mul_nonneg (D.band.nonneg _) (Real.rpow_pos_of_pos (hp x hx) _).le) _)
  have hn : ∃ x, w x ≠ 0 := by
    obtain ⟨x,hx⟩ := D.band.nonzero
    exact ⟨x,mul_ne_zero hx (pow_ne_zero _ (mul_ne_zero hx
      (Real.rpow_pos_of_pos (D.band.positive_freq x hx) _).ne'))⟩
  refine ⟨⟨w,D.band.continuous.mul (hc.pow r),D.band.compact.mul_right,hw,hp,hn⟩,?_⟩
  intro x hx
  have hs : ContDiffAt ℝ ∞ (D.chi 3) x := (D.smooth x hx).mul
    (contDiffAt_id.rpow (contDiffAt_const (c:=(↑(3:ℕ):ℝ)/2)) hx.ne')
  exact (D.smooth x hx).mul (hs.pow r)

lemma boost_chi (D : Cutoff) (r : ℕ) (x : ℝ) :
    (boost D r).chi 3 x = D.chi 3 x ^ (r+1) := by
  change D.band.weight x * D.chi 3 x ^ r * x ^ ((↑(3:ℕ):ℝ)/2) = _
  rw [pow_succ,mul_comm (D.band.weight x),mul_assoc]
  rfl

lemma boost_away (hd : Away D) (r : ℕ) : Away (boost D r) := by
  obtain ⟨d,hd,h⟩ := hd
  exact ⟨d,hd,fun x hx => h x (left_ne_zero_of_mul
    (show D.band.weight x * D.chi 3 x ^ r ≠ 0 from hx))⟩

lemma boost_surrounds (H : Surrounds D C) (r : ℕ) : Surrounds (boost D r) C := by
  refine ⟨boost_away H.away r,fun x hx => ?_,fun x => ?_⟩
  · rw [boost_chi,H.plateau x hx,one_pow]
  rw [boost_chi,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (H.bound x)

def Merge (D C E : Cutoff) : Prop :=
  ∀ x, D.chi 3 x * C.chi 3 x = E.chi 3 x

lemma Merge.flip (H : Merge D C E) : Merge C D E := fun x => (mul_comm _ _).trans (H x)

lemma merge_outer (D : Cutoff) : Merge D D (boost D 1) := by
  intro x
  rw [boost_chi,sq]

lemma merge_powers (D : Cutoff) (r s : ℕ) :
    Merge (boost D r) (boost D s) (boost D (r+s+1)) := by
  intro x
  rw [boost_chi,boost_chi,boost_chi,← pow_add,show r+1+(s+1)=r+s+1+1 by omega]

lemma merge_inner (H : Surrounds D C) : Merge D C C := by
  intro x
  by_cases hx : C.band.weight x = 0
  · simp [Cutoff.chi,hx]
  rw [H.plateau x hx,one_mul]

lemma Merge.filter (H : Merge D C E) (K : Body) (h : ℝ) :
    band K D h * band K C h = band K E h := by
  apply ext_basis
  intro i
  change band K D h (band K C h (basis K i)) = _
  rw [band_basis,map_smul,band_basis,band_basis,smul_smul,mul_comm]
  simp only [bandCoeff,← Complex.ofReal_mul,H _]

lemma Merge.wave (H : Merge D C E) (K : Body) (h t s : ℝ) :
    (U K t * band K D h) * (U K s * band K C h) = U K (t+s) * band K E h := by
  rw [mul_assoc,← mul_assoc (band K D h),band_commute,mul_assoc (U K s),
    H.filter,← mul_assoc,group]

end Polygon.Hexagon.Packet.Spectral.Window

