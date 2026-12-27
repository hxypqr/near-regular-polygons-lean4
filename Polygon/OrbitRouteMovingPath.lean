import Polygon.OrbitRouteMovingFlight

/-! # Uniform gate action at every intermediate time on a physical ray -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Tail Shear.Billiard Shear.Billiard.Angular
open scoped SchwartzMap

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {A : Layout n} {z : space n} {h r b : ℝ} {S T : Set 𝓢(Plane,ℂ)}

def TransferAt (G : EvenFamily hn hR A) (z : space n) (x ξ : Plane) (t : ℝ)
    (e : Plane ≃ᵢ Plane) (y u : Plane) (i : Option (Fin n)) (h : ℝ)
    (S T : Set 𝓢(Plane,ℂ)) (M q : ℝ) :=
  ∀ (hh : h ∈ Ioc (0:ℝ) 1) (g : 𝓢(Plane,ℂ)), g ∈ S → ∀ j : Fin A.count,
    ∃ f ∈ T, ∀ V : Region,
      ‖(G.m z j).multiplier (fold V z i (Region.pull e (wave t (packet g hh.1 x ξ)))) -
        arrivalPhase e ξ t h • fold V z i (packet f hh.1 y (‖ξ‖ • u))‖ ≤ M*h^q

theorem uniform_transfer (G : EvenFamily hn hR A) (ha : A.Smooth)
    (hs : Bornology.IsVonNBounded ℂ S) (m : ℕ) (hr : 0 < r) (hb : 0 < b) (B D q : ℝ) :
    ∃ (T : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ T ∧ 0 ≤ M ∧
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall (0:space n) d,
    ∀ {K : Body} {x ξ p v y u : Plane} {t : ℝ} {c w : List (Fin n)} {i : Option (Fin n)},
    ‖ξ‖ ∈ Icc b B → |t| ≤ D → Lift z K x ξ c p v → PhysicalSweep z K p v t w y u →
    diskChart z K y (r*h^angleExponent m) i →
      TransferAt G z x ξ t (Shear.Path.iso z (c++w)) y u i h S T M q := by
  obtain ⟨C,hC,hc⟩ := developed_travel hb B D hs q
  obtain ⟨T,M,hT,hM,d,hd,hm⟩ := uniform_gate G ha (propagated_bounded hb B D hs) m hr q
  refine ⟨T,2*C+M,hT,by positivity,d,hd,?_⟩
  filter_upwards [hc,hm] with h h₁ h₂ z hz
  intro K x ξ p v y u t c w i hξ ht J hw hi hh g hg j
  let e := Shear.Path.iso z (c++w)
  obtain ⟨f,hf,he⟩ := h₁ hh.1 t ht x ξ hξ g hg e
  obtain ⟨h₃,h₄⟩ := lift_coordinates J hw
  unfold e at he
  rw [h₃,h₄] at he
  obtain ⟨f',hf',hu⟩ := h₂ z hz K y i hi hh f hf j
  refine ⟨f',hf',fun V => ?_⟩
  let amp0 := arrivalPhase e ξ t h
  let P := packet f hh.1 y (‖ξ‖ • u)
  let Q := packet f' hh.1 y (‖ξ‖ • u)
  let H := (G.m z j).multiplier
  let F := fold V z i
  let v₀ := Region.pull e (wave t (packet g hh.1 x ξ))
  have hb₁ : ‖H (F v₀) - H (F (amp0 • P))‖ ≤ 2*(C*h^q) := by
    rw [←map_sub,←map_sub]
    refine ((G.m z j).clip_le _).trans ?_
    rw [one_mul]
    exact (fold_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left he zero_le_two)
  have hb₂ : ‖H (F (amp0 • P)) - amp0 • F Q‖ ≤ M*h^q := by
    rw [map_smul,map_smul,←smul_sub,norm_smul,arrivalPhase_norm,one_mul]
    exact hu _ _
  change ‖H (F v₀) - amp0 • F Q‖ ≤ _
  rw [←sub_add_sub_cancel (H (F v₀)) (H (F (amp0 • P))) (amp0 • F Q),add_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add hb₁ hb₂)

theorem transport_transfer (G : EvenFamily hn hR A) (ha : A.Smooth)
    (hs : Bornology.IsVonNBounded ℂ S) (m : ℕ) (hr : 0 < r) (hb : 0 < b) (B D q : ℝ) :
    ∃ (T : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ T ∧ 0 ≤ M ∧
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall (0:space n) d,
    ∀ {K : Body} {x ξ : Plane} {t : ℝ}, ‖ξ‖ ∈ Icc b B → t ≤ D →
    Transport z K r (h^angleExponent m) t x ξ →
    ∃ (c : List (Fin n)) (p v : Plane), Lift z K x ξ c p v ∧
    ∃ (w : List (Fin n)) (y u : Plane), PhysicalSweep z K p v t w y u ∧
    ∀ s ∈ Icc 0 t, ∃ (f l : List (Fin n)) (x' ξ' : Plane) (i : Option (Fin n)),
      w = f ++ l ∧ PhysicalSweep z K p v s f x' ξ' ∧
      diskChart z K x' (min r 1*h^angleExponent m/64) i ∧
      TransferAt G z x ξ s (Shear.Path.iso z (c++f)) x' ξ' i h S T M q := by
  have hr' : 0 < min r 1/64 := by positivity
  obtain ⟨T,M,hT,hM,d,hd,hc⟩ := uniform_transfer G ha hs m hr' hb B D q
  refine ⟨T,M,hT,hM,d,hd,?_⟩
  filter_upwards [hc] with h he z hz
  intro K x ξ t hξ ht H
  obtain ⟨c,p,v,J,w,y,u,hw,_,hf,_⟩ := H
  refine ⟨c,p,v,J,w,y,u,hw,fun s hs' => ?_⟩
  obtain ⟨f,l,x',ξ',he',hw',hd',_⟩ := hf s hs'
  obtain ⟨i,hi⟩ := chart_of_flat hd'
  exact ⟨f,l,x',ξ',i,he',hw',hi,he z hz hξ (by rw [abs_of_nonneg hs'.1];exact hs'.2.trans ht)
    J hw' (by rwa [div_mul_eq_mul_div])⟩

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

