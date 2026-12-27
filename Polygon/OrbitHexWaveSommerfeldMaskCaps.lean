import Polygon.OrbitHexWaveSommerfeldMaskTest

/-! Uniform bounds for all the factors in the two smooth packet tests.
No shielding, localization, or geometric hypotheses are needed here. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CutOrder
open Hexagon.Packet Hexagon.Packet.Spectral Angular
variable {n : ℕ} {F : Fin (n+1) → FilterMask} {K : Fin (n+1) → Op}

lemma reject_norm (f u : FilterMask) : ‖reject f u‖ ≤ 2 := by
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) f.multiplier_bound).trans ?_)
  have h : ‖(1:Op)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by rw [one_mul]; exact le_rfl)
  exact (norm_sub_le _ _).trans (by linarith [u.multiplier_bound])

structure PacketCaps (F : Fin (n+1) → FilterMask) (K : Fin (n+1) → Op) (M : ℝ) : Prop where
  passes : ∀ i, ‖K i‖ ≤ M
  front_bound : ∀ i, ‖front F K i‖ ≤ M
  back_bound : ∀ i, ‖back F K i‖ ≤ M
  front_product : ∀ {r : ℕ} [NeZero r] {s : Finset (Fin (n+1))} (ha : s.card = r) i,
    ‖(follow ha (front F K) i).prod‖ ≤ M
  back_product : ∀ {r : ℕ} [NeZero r] {s : Finset (Fin (n+1))} (ha : s.card = r) i,
    ‖(follow ha (back F K) i).prod‖ ≤ M
  left_first : ∀ j u, ‖K j * reject (F j) u‖ ≤ M
  right_first : ∀ {r : ℕ} [NeZero r] {s : Finset (Fin (n+1))} (ha : s.card = r) i k,
    ‖(follow ha (front F K) i).prod * front F K k‖ ≤ M
  left_last : ∀ {r : ℕ} [NeZero r] {s : Finset (Fin (n+1))} (ha : s.card = r) i j
    (v : FilterMask), ‖K j * v.multiplier * (follow ha (back F K) i).prod‖ ≤ M
  right_last : ∀ k u, ‖reject (F (previous k)) u * front F K k‖ ≤ M

theorem packet_caps (F : Fin (n+1) → FilterMask) {B : ℝ} {d : ℕ}
    (hd : n+1 ≤ d) (hb : 1 ≤ B) (hK : ∀ i, ‖K i‖ ≤ B) :
    PacketCaps F K (2 * B^d * B^d) := by
  have h₀ : 0 ≤ B := zero_le_one.trans hb
  have h₁ := one_le_pow₀ hb (n:=d)
  have h₂ : B ≤ B^d := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ d by omega)
  have h₃ : 2 * B^d ≤ 2 * B^d * B^d :=
    le_mul_of_one_le_right (by positivity) h₁
  have h₄ : B^d ≤ 2 * B^d * B^d := (show B^d ≤ 2*B^d by linarith).trans h₃
  have h₅ : B^d * B^d ≤ 2 * B^d * B^d :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hf (i) : ‖front F K i‖ ≤ B :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (F i).multiplier_bound).trans (hK i))
  have hg (i) : ‖back F K i‖ ≤ B :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (F (previous i)).multiplier_bound).trans (hK i))
  have hp {r : ℕ} [NeZero r] {s : Finset (Fin (n+1))} (ha : s.card = r) (i : Fin r)
      (X : Fin (n+1) → Op) (hx : ∀ l, ‖X l‖ ≤ B) :
      ‖(follow ha X i).prod‖ ≤ B^d :=
    (follow_bound ha X i hb (fun j _ => hx j)).trans (pow_le_pow_right₀ hb hd)
  refine ⟨fun i => (hK i).trans (h₂.trans h₄),fun i => (hf i).trans (h₂.trans h₄),
    fun i => (hg i).trans (h₂.trans h₄),fun ha i => (hp ha i _ hf).trans h₄,
    fun ha i => (hp ha i _ hg).trans h₄,?_,?_,?_,?_⟩
  · intro j u
    refine (norm_mul_le _ _).trans ((mul_le_mul ((hK j).trans h₂)
      (reject_norm _ _) (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_comm]
    exact h₃
  · intro r hr s ha i k
    exact (norm_mul_le _ _).trans ((mul_le_mul (hp ha i _ hf)
      ((hf k).trans h₂) (norm_nonneg _) (by positivity)).trans h₅)
  · intro r hr s ha i j v
    have hv : ‖K j * v.multiplier‖ ≤ B^d := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) v.multiplier_bound).trans ((hK j).trans h₂))
    exact (norm_mul_le _ _).trans ((mul_le_mul hv (hp ha i _ hg)
      (norm_nonneg _) (by positivity)).trans h₅)
  · intro k u
    exact (norm_mul_le _ _).trans ((mul_le_mul (reject_norm _ _) ((hf k).trans h₂)
      (norm_nonneg _) (by norm_num)).trans h₃)

end Polygon.Transfer.NormalForm.Sectors.CutOrder

namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))} {p : space N} {K : Body} {h : ℝ}
open CutOrder Shear.Billiard Shear.Billiard.Angular

theorem packet_cap (Y : Mesh P) (Z : Slab) (hc : Away C) (hd : Away D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (K : Body) (h : ℝ) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S),
      PacketCaps (Y.gates S w) (Y.passes Z hc hd K h S) M := by
  obtain ⟨B,hb,hB⟩ := Y.steps_cap Z hc hd
  refine ⟨2*B^(P.n+1)*B^(P.n+1),?_,fun K h S w =>
    packet_caps _ (slot_count (P:=P) S) hb (fun i => hB (S.label i) K h)⟩
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb)) (one_le_pow₀ hb)

end Polygon.Transfer.NormalForm.Sectors.Mesh

