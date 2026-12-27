import Polygon.OrbitHexWaveSommerfeldSlabGap
import Polygon.OrbitHexWaveSommerfeldSlabTrace

/-! The estimates require only a finite partition satisfying the
local propagator identity. No restriction is imposed on the number
of polygon sides, spatial masks, or orthonormal basis elements. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Set Tail Transfer NormalForm.Cone

variable {α : Type} [Fintype α] {K : Body} {C D : Cutoff} {W : Slab}
  {m : α → FilterMask} {h t : ℝ} {T : Cutoff → α → Operators Ambient}

structure Family (K : Body) (m : α → FilterMask) (W : Slab) (h t : ℝ)
    (T : Cutoff → α → Operators Ambient) : Prop where
  total : ∀ x ∈ interior K.pts, ∑ i, (m i).f x = 1
  slab_eq : ∀ {C : Cutoff} (hc : Away C) (i : α),
    T C i = padded K (smooth K W hc h t) * (m i).multiplier

namespace Family
variable (H : Family K m W h t T)
include H

lemma slab_separated (hc : Away C) (hd : Away D) {i j : α} {R : ℝ}
    (hu : W.hi < R) (g : Gap (m i) (m j) R) :
    T C i * T D j = 0 := by
  rw [H.slab_eq hc,H.slab_eq hd,padded_cut,padded_cut,
    padded_product,← mul_assoc,mul_assoc (Window.smooth K W hc h t),
    mul_assoc (Window.smooth K W hc h t),g.smooth_zero hu K hd h t,mul_zero]
  ext1 x
  rw [padded_apply]
  rfl

lemma slab_norm
    (hd : Away D) (i : α) :
    ‖T D i‖ ≤ Window.cap W hd := by
  rw [H.slab_eq hd]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (m i).multiplier_bound).trans ?_
  exact (padded_bound _ _).trans (smooth_norm W hd K h t)

lemma slab_pair
    (hd : Away D) {M : ℝ} (hm : Budget M (fun i => ‖smoothCoeff K W hd h t i‖^4))
    (i j : α) : Square (T D i * T D j) M := by
  rw [H.slab_eq hd,H.slab_eq hd,← mul_assoc]
  have hu := (double_square (smooth_diagonal K W hd h t) hm (m i).multiplier).right
    (m j).multiplier
  have hb (l : α) : ‖(m l).multiplier‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (m l).multiplier_bound
  have hx := (tsum_nonneg (fun l => by positivity : ∀ l, 0 ≤ ‖smoothCoeff K W hd h t l‖^4)).trans hm.2
  intro ι b
  refine ⟨(hu ι b).1,(hu ι b).2.trans ?_⟩
  exact (mul_le_of_le_one_left (by positivity) (hb j)).trans (mul_le_of_le_one_left hx (hb i))

lemma slab_bound
    (hc : Away C) (hd : Away D) {n : ℕ} (hn : 4 ≤ n)
    {P : ℝ} (hm : Budget (P/h^2) (fun i => ‖smoothCoeff K W hd h t i‖^4))
    (w : Fin (n+1) → α) :
    TraceBound (chain (T D) (T C) n w)
      (((P+(Window.cap W hd ^ (n-4) * Window.cap W hc)^2*P)/2)/h^2) := by
  have hx := (tsum_nonneg (fun l => by positivity : ∀ l, 0 ≤ ‖smoothCoeff K W hd h t l‖^4)).trans hm.2
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hr
  subst n
  rw [Nat.add_sub_cancel]
  have hs := trace_chain hx (cap_nonneg W hd) (H.slab_norm hd)
    (H.slab_norm hc)
    (H.slab_pair hd hm) r w
  rw [show ((P+(Window.cap W hd ^ r * Window.cap W hc)^2*P)/2)/h^2 =
      (P/h^2+(Window.cap W hd ^ r * Window.cap W hc)^2*(P/h^2))/2 by ring]
  exact hs

lemma sum_identity (A : Operators (Mass K)) :
    padded K A = ∑ i, padded K A * (m i).multiplier := by
  let e := (Fintype.equivFin α).symm
  have hq : ∀ x ∈ interior K.pts, ∑ j, (m (e j)).f x = 1 := by
    intro x hx
    exact (e.sum_comp (fun i => (m i).f x)).trans (H.total x hx)
  exact (Charts.padded_resolve (fun j => m (e j)) hq A).trans
    (e.sum_comp (fun i => padded K A * (m i).multiplier))

end Family

open scoped Classical
def paths {β : Type} [Fintype β] (m : β → FilterMask) (t : ℝ) (n : ℕ) : Finset (Fin (n+1) → β) :=
  Finset.univ.filter (cyclic (fun i j => Reach (m i) (m j) |t|)
    (fun i j => Reach (m i) (m j) |t|) n)

theorem Family.slab_live (H : Family K m W h t T) {n : ℕ} {δ : ℝ}
    (ht : ∀ i j, ¬ Gap (m i) (m j) (|t|+δ) → Reach (m i) (m j) |t|)
    (ha : W.hi < |t|+δ)
    (hc : Away C) (hd : Away D) (hn : 4 ≤ n)
    {M : ℝ} (hm : Budget M (fun i => ‖smoothCoeff K W hd h t i‖^4))
    {ι : Type} (b : HilbertBasis ι ℂ Ambient) {w : Fin (n+1) → α}
    (hne : spatialTrace b (chain (T D) (T C) n w) ≠ 0) : w ∈ paths m t n := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hr
  subst n
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,trace_cyclic
    (T:=T D) (Z:=T C) (H.slab_pair hd hm)
    ?_ ?_ ?_ b r w hne⟩
  · exact fun i j he => ht i j fun g => he (H.slab_separated hd hd ha g)
  · exact fun i j he => ht i j fun g => he (H.slab_separated hd hc ha g)
  · exact fun i j he => ht i j fun g => he (H.slab_separated hc hd ha g)

theorem Family.slab_trace (H : Family K m W h t T) {n : ℕ} {δ : ℝ}
    (ht : ∀ i j, ¬ Gap (m i) (m j) (|t|+δ) → Reach (m i) (m j) |t|)
    (ha : W.hi < |t|+δ)
    (hc : Away C) (hd : Away D) (hn : 4 ≤ n)
    {M : ℝ} (hm : Budget (M/h^2) (fun i => ‖smoothCoeff K W hd h t i‖^4))
    {ι : Type} (b : HilbertBasis ι ℂ Ambient) :
    (∑ w ∈ paths m t n, spatialTrace b (chain (T D) (T C) n w)) =
      Strict.trace (basis K) (Window.smooth K W hd h t ^ n * Window.smooth K W hc h t) := by
  have hbd := H.slab_bound hc hd hn hm
  have he : ∑ w ∈ paths m t n, spatialTrace b (chain (T D) (T C) n w) =
      ∑ w, spatialTrace b (chain (T D) (T C) n w) := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun w _ hw' => ?_)
    exact not_ne_iff.mp (fun hne => hw' (H.slab_live ht ha hc hd hn hm b hne))
  rw [he]
  have h₁ : ∑ i, T D i = padded K (Window.smooth K W hd h t) :=
    (Finset.sum_congr rfl (fun i _ => H.slab_eq hd i)).trans (H.sum_identity _).symm
  have h₂ : ∑ i, T C i = padded K (Window.smooth K W hc h t) :=
    (Finset.sum_congr rfl (fun i _ => H.slab_eq hc i)).trans (H.sum_identity _).symm
  have hu := trace_sum (T:=T D) (Z:=T C) b n hbd
  rw [h₁,h₂,padded_iterate] at hu
  refine hu.symm.trans ?_
  have ha := smooth_diagonal K W hc h t
  have hb := smooth_power K W hd h t n
  rw [Window.trace_eq ha hb]
  refine (spatial_sum b ?_ (product_sum ha (smooth_abs K hd hn hm).1).norm).tsum_eq
  intro i
  change (Window.smooth K W hd h t ^ n) (Window.smooth K W hc h t (basis K i)) = _
  rw [ha,map_smul,hb,smul_smul]

end Polygon.Hexagon.Packet.Spectral.Window

