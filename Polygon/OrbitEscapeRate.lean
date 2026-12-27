import Polygon.OrbitEscapeEnvelope

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff Classical

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

namespace Mobile
open Mesh
variable (F : Mobile Y Z)

abbrev pulses (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (l : Fin (S.degree+1) → Beam.Image) (x : space N) (h s : ℝ) :=
  Y.partialPath Z S (beams (Y.A.edge ∘ w) (elapsed P S) X) J (h • s • x) h l

set_option maxHeartbeats 1200000 in
theorem signed_rate (H : Surrounds D C) (x : space N) (q : ℝ)
    (he : F.TestRapid C D x S w i (pulses Y Z S w X J l x)
      (fun t => (F.G.m (t • x) (w i)).f)) :
    Rate q (F.signedValue C D S w X J l x) := by
  let G := pulses Y Z S w X J l x
  have hb : BoundedPulses G := (Y.mixed_control S w Z X J l x).2
  obtain ⟨k,hk⟩ := exists_nat_gt q
  apply Rate.lower _ hk.le
  let n := 2*(S.degree+1)
  obtain ⟨A,hA,ha⟩ := Mesh.image_uniform (P:=P) (S:=S) i H hb
  obtain ⟨B,hB,hb'⟩ := he (k+n)
  obtain ⟨g,hg,hg'⟩ := F.envelope S
  let M := ∫ X, g X
  let Bf := ∫ Q, ‖slotFrequency S C D Q‖
  refine ⟨M * Bf * (A*B),?_⟩
  filter_upwards [ha,hb',along_arc x F.ready,along_arc x (normal_data hn hR),self_mem_nhdsWithin]
    with h h₁ h₂ h₃ h₄ hh s hs
  change 0 < h at hh
  let K := domain hn hR x h s
  let U := F.place _ (h₃ s hs)
  have hi : Integrable (U.imageField C D K h S w (G h s)) :=
    F.mixed_integrable C D S w X J (h₃ s hs) (h₄ s hs) h l
  change ‖U.imageIntegral C D K h S w (G h s)‖ ≤ _
  rw [U.image_slice C D K h S w i _ hi,Real.rpow_natCast]
  have hf := (slotFrequency_integrable S C D).norm
  have hd : M * Bf * (A*B) * h^k = ∫ Q, M * ‖slotFrequency S C D Q‖ * (A*B*h^k) := by
    rw [integral_mul_const,integral_const_mul,mul_assoc (M*Bf)]
  rw [hd]
  refine norm_integral_le_of_norm_le ((hf.const_mul M).mul_const _) ?_
  filter_upwards with Q
  have hd' : M * ‖slotFrequency S C D Q‖ * (A*B*h^k) =
      ∫ X, g X * ‖slotFrequency S C D Q‖ * (A*B*h^k) := by
    rw [integral_mul_const,integral_mul_const]
  rw [hd']
  refine norm_integral_le_of_norm_le ((hg.mul_const _).mul_const _) ?_
  filter_upwards with X
  have hx := (U.siteMass_nonneg S X).trans (hg' _ (h₃ s hs) X)
  by_cases ho : U.imageOuter C D K h S w i (G h s) X Q = 0
  · rw [ho,zero_mul,norm_zero]
    positivity
  rw [norm_mul]
  have hu := (h₁ s hs U w K X Q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hg' _ (h₃ s hs) X) (norm_nonneg _)) (by positivity))
  have hv : ‖∫ y in interior K.pts, U.imagePair S w i (G h s) X Q y‖ ≤ B*h^(k+n) := by
    have ht := h₂ s hs (X,Q) ⟨h₃ s hs,ho⟩
    rw [mul_smul] at ht
    exact ht
  refine (mul_le_mul hu hv (norm_nonneg _) (by positivity)).trans ?_
  rw [pow_add,mul_assoc (g X * ‖slotFrequency S C D Q‖)]
  apply le_of_eq
  unfold n
  field_simp

end Mobile
end Polygon.Transfer.NormalForm.Sectors
