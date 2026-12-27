import Polygon.OrbitPacketBefore

/-! Angular windows on small interior and wall charts of an actual ray. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent Coherent.Moving Shear.Billiard Shear.Billiard.Angular
open CutOrder ContinuousLinearMap Metric
open scoped SchwartzMap ContDiff Fin.CommRing ComplexConjugate
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
    {A : Finset (Fin (S.degree+1))}
    {z : space N} {K : Body} {U : Set 𝓢(Plane,ℂ)} {r b a : ℝ}

lemma thin_transport {t : ℝ} {x ξ : Plane} (H : NearTable z K)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hle : b ≤ r)
    (ht : Transport z K r a t x ξ) : Transport z K b a t x ξ := by
  obtain ⟨c,q,d,J,w,y,v,hw,hl,hf,hg⟩ := ht
  refine ⟨c,q,d,J,w,y,v,hw,hl,?_,?_⟩
  · intro s hs
    obtain ⟨f,l,p,e,hw',hp,_,hd⟩ := hf s hs
    have ha' := ha.1
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right b 1) ha'.le
    have h₂ := mul_le_mul_of_nonneg_right (min_le_left b 1) ha'.le
    have h₃ := mul_le_mul_of_nonneg_right (show b ≤ r+s by linarith [hs.1]) ha'.le
    refine ⟨f,l,p,e,hw',hp,H.flat_disk hp.ends (mem_ball_self (by positivity))
      (by linarith [ha.2]) (fun j => ?_),fun j => ?_⟩
    · linarith [hd j,show 0 < min b 1 * a by positivity]
    linarith [hd j,mul_le_mul_of_nonneg_right hle ha'.le]
  intro l hl p hp
  exact hg l hl p (by linarith [mul_le_mul_of_nonneg_right hle ha.1.le])

lemma interior_screen_exact {D W : FilterMask} {u v : Ambient}
    (he : ∀ᵐ p ∂volume, p ∈ interior K.pts → D.f p ≠ 0 → v p = W.f p * u p) :
    W.multiplier (D.multiplier (fold (room K) z none u)) =
      D.multiplier (fold (room K) z none v) := by
  let B := Charts.mask (interior K.pts) isOpen_interior.measurableSet
  change W.multiplier (D.multiplier (B.multiplier u)) = D.multiplier (B.multiplier v)
  apply Lp.ext
  filter_upwards [W.clip_ae (D.clip (B.clip u)), D.clip_ae (B.clip u), D.clip_ae (B.clip v),
    B.clip_ae u, B.clip_ae v,he] with p h₁ h₂ h₃ h₄ h₅ he'
  change W.clip (D.clip (B.clip u)) p = D.clip (B.clip v) p
  rw [h₁,h₂,h₃,h₄,h₅]
  by_cases hd : D.f p = 0
  · simp [hd]
  by_cases hp : p ∈ interior K.pts
  · rw [he' hp hd]
    ring
  have hb : B.f p = 0 := indicator_of_notMem hp (fun _ => (1:ℂ))
  simp [hb]

set_option maxHeartbeats 850000 in
theorem wall_screen_tail (hs : Bornology.IsVonNBounded ℂ U) (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ U, ∀ h ∈ Ioc (0:ℝ) 1, ∀ hh : 0 < h,
    ∀ (x ξ : Plane) (K : Body) (e : Plane ≃ᵢ Plane) (D W : FilterMask),
      (∀ p ∈ interior K.pts, D.f p ≠ 0 → W.f p ≠ 1 →
        b*h^angleExponent m ≤ dist p x ∧ b*h^angleExponent m ≤ dist (e p) x) →
      let v := (room K).oddPart e (Coherent.Moving.packet g hh x ξ)
      ‖W.multiplier (D.multiplier v) - D.multiplier v‖ ≤ M*h^q := by
  obtain ⟨C,hC,hc⟩ := state_tail hs m hb q
  refine ⟨2*(2*C*weightCost),by unfold weightCost; positivity,?_⟩
  intro g hg h hh hh' x ξ K e D W he v
  let f := Coherent.Moving.packet g hh' x ξ
  let B := Charts.mask (interior K.pts) isOpen_interior.measurableSet
  let T : Operators Ambient := W.multiplier * D.multiplier * B.multiplier - D.multiplier * B.multiplier
  have he₁ (E : Plane ≃ᵢ Plane) (u : Ambient) (hu : ∀ᵐ p ∂volume, u p = f (E p))
      (hd : ∀ p ∈ interior K.pts, D.f p ≠ 0 → W.f p ≠ 1 → b*h^angleExponent m ≤ dist (E p) x) :
      ‖T u‖ ≤ 2*C*weightCost*h^q := by
    rw [mul_right_comm _ weightCost]
    apply lp_dominating E x
    have hh₀ := hh.1
    filter_upwards [hu, (Region.preserving E).quasiMeasurePreserving.ae (packet_ae g hh' x ξ),
      Lp.coeFn_sub (W.clip (D.clip (B.clip u))) (D.clip (B.clip u)),
      W.clip_ae (D.clip (B.clip u)), D.clip_ae (B.clip u), B.clip_ae u,
      D.bounded,W.bounded] with p hp hp' h₁ h₂ h₃ h₄ h₅ h₆
    change f (E p) = state g h x ξ (E p) at hp'
    change ‖(W.clip (D.clip (B.clip u)) - D.clip (B.clip u)) p‖ ≤ _
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄,hp,hp']
    have hpos := mul_nonneg (by positivity : 0 ≤ 2*C*h^q) (Coherent.weight_nonneg (E p-x))
    by_cases hk : p ∈ interior K.pts
    case neg =>
      have hb' : B.f p = 0 := indicator_of_notMem hk (fun _ => (1:ℂ))
      rw [hb',zero_mul,mul_zero,mul_zero,sub_self,norm_zero]
      exact hpos
    have hb' : B.f p = 1 := indicator_of_mem hk (fun _ => (1:ℂ))
    rw [hb',one_mul]
    by_cases hD : D.f p = 0
    · rw [hD,zero_mul,mul_zero,sub_self,norm_zero]
      exact hpos
    by_cases hW : W.f p = 1
    · rw [hW,one_mul,sub_self,norm_zero]
      exact hpos
    rw [← sub_one_mul,norm_mul,norm_mul]
    have hW' := (norm_sub_le (W.f p) 1).trans (show ‖W.f p‖ + ‖(1:ℂ)‖ ≤ 2 by
      rw [norm_one]; linarith)
    refine (mul_le_mul hW' ((mul_le_of_le_one_left (norm_nonneg _) h₅).trans
      (hc g hg h hh x ξ _ (hd p hk hD hW))) (by positivity) (by norm_num)).trans_eq ?_
    ring
  have h₁ := he₁ (IsometryEquiv.refl Plane) f (ae_of_all _ fun _ => rfl)
    (fun p hp hD hW => (he p hp hD hW).1)
  have h₂ := he₁ e (Region.pull e f) (Region.pull_ae e f)
    (fun p hp hD hW => (he p hp hD hW).2)
  change ‖T (f-Region.pull e f)‖ ≤ _
  rw [map_sub]
  exact (norm_sub_le _ _).trans (by linarith)

lemma window_width {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (m : ℕ) :
    h ^ angleExponent m ∈ Ioc (0:ℝ) 1 := by
  have hα : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact ⟨Real.rpow_pos_of_pos hh.1 _,Real.rpow_le_one hh.1.le hh.2 hα⟩

lemma vacant_front (F : Mobile Y Z) (hF : F.Ready z)
    (hc : Away C) (hd : Away D) (hn' : Tail.Fan.NormalData (body hn hR z) z)
    {h : ℝ} (hh : 0 < h) (u : Ambient)
    (he : ¬(Y.A.supports (w (previous i)) ∩ interior (body hn hR z).pts).Nonempty) :
    let Y' := F.place z hF
    let W := Y'.gates S w
    let P₀ := Y'.passes Z hc hd (body hn hR z) h S
    (Y'.barriers S w (previous i) * P₀ i) ((W i).multiplier u) = 0 := by
  intro Y' W P₀
  let O : FilterMask := ⟨fun _ => 0,aestronglyMeasurable_const,ae_of_all _ fun _ => by simp⟩
  have h₀ : ∀ x, ∃ a : ℝ, O.f x = ↑a := fun _ => ⟨0,Complex.ofReal_zero.symm⟩
  have ho : reject (W i) O = (W i).multiplier := by
    ext1 f
    apply Lp.ext
    filter_upwards [reject_ae (W i) O f,(W i).clip_ae f] with x h h'
    exact h.trans (Eq.trans (by simp [outsideWeight,O]) h'.symm)
  obtain ⟨_,_,hp⟩ := Y'.pinned_bounds Z hF.double hc hd
  have h₁ := (hp hF.valid hn' hh S w i h₀ u (le_refl (0:ℝ))).1
    (fun x hx => (he ⟨x,hF.support _ hx.1,hx.2⟩).elim)
  rw [mul_zero] at h₁
  rw [←ho]
  exact norm_le_zero_iff.mp h₁

end Polygon.Transfer.NormalForm.Sectors.Mesh
