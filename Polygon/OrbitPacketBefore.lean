import Polygon.OrbitPacketFinishImages

/-! Uniform propagation up to the final smooth multiplier. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap


set_option maxHeartbeats 2400000 in
theorem before_family_ray (G : EvenFamily hn hR Y.A) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (I : List (Fin (S.degree+1))) (last : Fin (S.degree+1))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (B : ℝ)
    {V : Set 𝓢(Plane,ℂ)} (hV : Bornology.IsVonNBounded ℂ V) (m : ℕ) (q : ℝ) :
    let T := courseTime P S (I++[last])
    ∃ (U : Set 𝓢(Plane,ℂ)) (M : ℝ), Bornology.IsVonNBounded ℂ U ∧ 0 ≤ M ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ g ∈ V,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc σ B → ∀ K : Body, ∀ z ∈ Metric.closedBall (0:space N) d, Arena z K →
      let ρ := min r 1 * h^angleExponent m / 64
      ∀ (c w : List (Fin N)) (p v y e : Plane) (j l : Option (Fin N)),
      Lift z K x ξ c p v → PhysicalSweep z K p v T w y e →
      diskChart z K p ρ j → diskChart z K y ρ l →
      (∀ t ∈ Icc (0:ℝ) T, ∃ u F v', PhysicalSweep z K p v t u F v' ∧ FlatDisk z K F ρ) →
      ∀ a : Fin (S.degree+1) → Fin Y.A.count, ∃ β : ℂ, ‖β‖ = 1 ∧ ∃ F ∈ U,
        ‖Y.passes Z hc hd K h S last (Y.course G Z hc hd K z h S a I (view K z c j (Coherent.Moving.packet g hh x ξ))) -
          β • fold (room K) z l (Coherent.Moving.packet F hh y (‖ξ‖ • e))‖ ≤ M*h^q := by
  intro T
  obtain ⟨W,A,hW,hA,ha⟩ := pass_family_ray hz hc hd last hr hσ B hV m q
  by_cases hI : I = []
  · subst I
    refine ⟨W,A,hW,hA,1,zero_lt_one,?_⟩
    filter_upwards [ha] with h he hh g hg x ξ hξ K z hzz hK ρ c w p v y e j l J hw hj hl hf a
    have ht : T = elapsed P S last := by simp [T,courseTime]
    rw [ht] at hw hf
    obtain ⟨β,f,hβ,hf',hb⟩ := he hh g hg x ξ hξ K z hK c w p v y e j l J hw hj hl hf
    refine ⟨β,hβ,f,hf',?_⟩
    rw [norm_sub_rev]
    exact hb
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ := course_family_ray G hz hc hd I hI hr hσ B hV m q
  obtain ⟨W',A',hW',hA',ha'⟩ := pass_family_ray hz hc hd last hr hσ B hU m q
  obtain ⟨L,hL,hb⟩ := Y.steps_cap Z hc hd
  let t := courseTime P S I
  have hs := elapsed_pos (P:=P) S last
  have ht : T = t + elapsed P S last := by simp [T,t,courseTime]
  have hle : t ≤ T := by linarith
  have hpos : 0 < t := courseTime_pos hI
  refine ⟨W',L*M+A',hW',by positivity,d,hd',?_⟩
  filter_upwards [hm,ha'] with h he he' hh g hg x ξ hξ K z hzz hK ρ c w p v y e j l J hw hj hl hf a
  obtain ⟨f,u,p',v',_,hf₁,hf₂⟩ := hw.split hpos.le hle
  rw [show T-t = elapsed P S last by linarith] at hf₂
  obtain ⟨_,_,_,ht₁,ht₂⟩ := hf _ ⟨hpos.le,hle⟩
  rw [← (hf₁.unique_position hK ht₁).1] at ht₂
  obtain ⟨b,hb'⟩ := chart_of_flat ht₂
  obtain ⟨β,hβ,F,hF,hg'⟩ := he hh g hg x ξ hξ K z hzz hK c f p v p' v' j b J hf₁ hj hb'
    (fun t h => hf t ⟨h.1,h.2.trans hle⟩) a
  have hv : ‖v'‖ = 1 := hf₁.speed.trans J.direction
  have hx : ‖‖ξ‖ • v'‖ = ‖ξ‖ := by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  have hJ := hf₂.direct hK hs hv (hσ.trans_le hξ.1)
  obtain ⟨γ,F',hγ,hF',hg''⟩ := he' hh F hF p' (‖ξ‖ • v') (hx.symm ▸ hξ) K z hK [] u p' v' y e b l
    hJ hf₂ hb' hl (hf₁.flat_after hf₂ hK ht.ge hf)
  rw [view_empty,hx,norm_sub_rev] at hg''
  refine ⟨β*γ,by rw [norm_mul,hβ,hγ,one_mul],F',hF',?_⟩
  exact course_budget (hb (S.label last) K h) hβ hg' hg''

theorem course_last (G : EvenFamily hn hR Y.A) (Z : Slab) (hc : Away C) (hd : Away D)
    (K : Body) (z : space N) (h : ℝ) (S : Window.Schedule (P.n+1))
    (a : Fin (S.degree+1) → Fin Y.A.count) (I : List (Fin (S.degree+1))) (last : Fin (S.degree+1))
    (v : Ambient) :
    Y.course G Z hc hd K z h S a (I++[last]) v =
      (G.m z (a last)).multiplier (Y.passes Z hc hd K h S last
        (Y.course G Z hc hd K z h S a I v)) := by
  simp [course,mul_apply_eq_comp]


open Coherent CutOrder ContinuousLinearMap
open scoped ContDiff Fin.CommRing ComplexConjugate
variable {A : Finset (Fin (S.degree+1))} {w : Y.SlotWord S}

lemma itinerary_snoc {k : ℕ} [NeZero k] (ha : A.card = k)
    (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin k) :
    ∃ I, itinerary ha i = I ++ [previous (atSlot ha (i+1))] := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (between_pos ha hs i).ne'
  have h₁ := congrArg previous (arrival ha i)
  rw [previous_next,hd] at h₁
  unfold itinerary
  rw [hd,List.ofFn_succ']
  rw [List.concat_eq_append,Fin.val_last,←h₁,Nat.cast_succ,←add_assoc]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 2500000 in
theorem actual_front_decay (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    {k : ℕ} [NeZero k] (ha : A.card = k) (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin k)
    (hw : Y.Shielded Z S w (atSlot ha (i+1)))
    {r b a : ℝ} (hr : 0 < r) (hb : 0 < b) (hab : b ≤ a) (ht : InBandPass C D b a)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (m : ℕ) (q : ℝ) :
    let T := passage ha (elapsed P S) i
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∀ hF : F.Ready z, ∀ x ξ : Plane, InteriorPacket K h x →
      Retained z K r (h^angleExponent m) T b a x ξ →
      let mask := (F.place z hF).gates S w
      let P₀ := (F.place z hF).passes Z hc hd K h S
      ‖adjoint ((CutOrder.follow ha (CutOrder.front mask P₀) i).prod *
          CutOrder.front mask P₀ (atSlot ha (i+1))) ((G.dilate hh).scaled h x (-ξ))‖ ≤ E*h^q := by
  intro T
  obtain ⟨I,hI⟩ := itinerary_snoc ha hs i
  let j := atSlot ha (i+1)
  let g := G.asSchwartz hf hg
  have hV : Bornology.IsVonNBounded ℂ ({g} : Set 𝓢(Plane,ℂ)) :=
    Bornology.isVonNBounded_singleton g
  have he : courseTime P S (I++[previous j]) = T := by
    unfold j
    rw [←hI,itinerary_time]
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ :=
    before_family_ray F.G hz hc hd I (previous j) (half_pos hr) (half_pos hb) (2*a) hV m q
  rw [he] at hm
  obtain ⟨E,hE,hend⟩ := hw.passage_actions h₅ F hz hc hd hb hab ht X m q hr hM hU
  have hN : ∀ᶠ z in 𝓝 (0:space N), z ∈ Metric.closedBall (0:space N) d :=
    Metric.closedBall_mem_nhds _ hd'
  refine ⟨E,hE,?_⟩
  filter_upwards [hm,hend,along_arc X (near_tables h₅ hR),along_arc X hN] with h he₀ he₁ hk hd₀
    hh τ hτ z K hF x ξ hx hret mask P₀
  have hK : Arena z K := (hk τ hτ).toArena
  obtain ⟨h₁,h₂,htr⟩ := hret
  obtain ⟨c,w',p,v,y,e,j',l,hL,hw',hj,hl,hu,hg'⟩ := Coherent.Moving.retained hK htr
  obtain ⟨β,hβ,f,hf',hclose⟩ := he₀ hh g rfl x ξ ⟨h₁.le,h₂⟩ K z (hd₀ τ hτ) hK
    c w' p v y e j' l hL hw' hj hl hu w
  have hrev : Function.support G.reverse.g ⊆ Metric.ball 0 1 := by rwa [G.reverse_support]
  have hg'' (u : Plane) : g u = conj (G.reverse.g u) :=
    (starRingEnd_self_apply (G.g u)).symm
  rw [packet_scaled g hh x ξ G.reverse hg'',G.reverse.view_scaled hrev hh hK hx hL
    (by positivity) hj] at hclose
  let u := (G.reverse.dilate hh).scaled h x ξ
  let out := P₀ (previous j) (Y.course F.G Z hc hd K z h S w I u)
  have hpass : PassageOutput z K hh U r (h^angleExponent m) T (M*h^q) x ξ out :=
    ⟨c,w',p,v,y,e,l,hL,hw',hl,hg',β,hβ,f,hf',hclose⟩
  have hlast := (he₁ hh τ hτ hF T x ξ out h₁ h₂ hpass).2
  have hident : adjoint (CutOrder.follow ha (CutOrder.front mask P₀) i).prod
      ((G.dilate hh).scaled h x (-ξ)) =
      adjoint (mask (previous j)).multiplier (mirrorWave out) := by
    rw [← G.mirror_scaled]
    change adjoint (CutOrder.follow ha
      (CutOrder.front (fun l => F.G.m z (w l)) (Y.passes Z hc hd K h S)) i).prod
      (mirrorWave u) = adjoint (F.G.m z (w (previous j))).multiplier (mirrorWave out)
    rw [← itinerary_follow,adjoint_front,course_mirror,hI,course_last,adjoint_gate F.G,
      mirror_gate F.G]
    rfl
  rw [return_mul,mul_apply_eq_comp,hident]
  rw [return_mul] at hlast
  exact hlast

lemma itinerary_reverse_snoc {k : ℕ} [NeZero k] (ha : A.card = k)
    (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin k) :
    ∃ I, (itinerary ha i).reverse = I ++ [atSlot ha i + 1] := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (between_pos ha hs i).ne'
  unfold itinerary
  rw [hd,List.ofFn_succ,List.reverse_cons]
  simp only [Fin.val_zero,Nat.cast_zero,add_zero]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 2500000 in
theorem actual_back_decay (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    {k : ℕ} [NeZero k] (ha : A.card = k) (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin k)
    (hw : Y.Shielded Z S w (atSlot ha i))
    {r b a : ℝ} (hr : 0 < r) (hb : 0 < b) (hab : b ≤ a) (ht : InBandPass C D b a)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (m : ℕ) (q : ℝ) :
    let T := passage ha (elapsed P S) i
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∀ hF : F.Ready z, ∀ x ξ : Plane, InteriorPacket K h x →
      Retained z K r (h^angleExponent m) T b a x ξ →
      let mask := (F.place z hF).gates S w
      let P₀ := (F.place z hF).passes Z hc hd K h S
      ‖((F.place z hF).barriers S w (previous (atSlot ha i)) * P₀ (atSlot ha i) *
          (CutOrder.follow ha (back mask P₀) i).prod) ((G.dilate hh).scaled h x ξ)‖ ≤ E*h^q := by
  intro T
  obtain ⟨I,hI⟩ := itinerary_reverse_snoc ha hs i
  let j := atSlot ha i
  have hrev : Function.support G.reverse.g ⊆ Metric.ball 0 1 := by rwa [G.reverse_support]
  let g := G.reverse.asSchwartz (G.reverse_smooth hf) hrev
  have hV : Bornology.IsVonNBounded ℂ ({g} : Set 𝓢(Plane,ℂ)) :=
    Bornology.isVonNBounded_singleton g
  have he : courseTime P S (I++[j+1]) = T := by
    unfold j
    rw [←hI,←show courseTime P S (itinerary ha i) = T from itinerary_time ha i,
      courseTime,courseTime,List.map_reverse,List.sum_reverse]
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ :=
    before_family_ray F.G hz hc hd I (j+1) (half_pos hr) (half_pos hb) (2*a) hV m q
  rw [he] at hm
  obtain ⟨E,hE,hend⟩ := hw.passage_actions h₅ F hz hc hd hb hab ht X m q hr hM hU
  have hN : ∀ᶠ z in 𝓝 (0:space N), z ∈ Metric.closedBall (0:space N) d :=
    Metric.closedBall_mem_nhds _ hd'
  refine ⟨E,hE,?_⟩
  filter_upwards [hm,hend,along_arc X (near_tables h₅ hR),along_arc X hN] with h he₀ he₁ hk hd₀
    hh τ hτ z K hF x ξ hx hret mask P₀
  have hK : Arena z K := (hk τ hτ).toArena
  obtain ⟨h₁,h₂,htr⟩ := hret
  obtain ⟨c,w',p,v,y,e,j',l,hL,hw',hj,hl,hu,hg'⟩ := Coherent.Moving.retained hK htr
  obtain ⟨β,hβ,f,hf',hclose⟩ := he₀ hh g rfl x ξ ⟨h₁.le,h₂⟩ K z (hd₀ τ hτ) hK
    c w' p v y e j' l hL hw' hj hl hu (fun a => w (previous a))
  rw [packet_scaled g hh x ξ G (fun _ => rfl),G.view_scaled hg hh hK hx hL
    (by positivity) hj] at hclose
  let u := (G.dilate hh).scaled h x ξ
  let out := P₀ (j+1) (Y.course F.G Z hc hd K z h S (fun a => w (previous a)) I u)
  have hpass : PassageOutput z K hh U r (h^angleExponent m) T (M*h^q) x ξ out :=
    ⟨c,w',p,v,y,e,l,hL,hw',hl,hg',β,hβ,f,hf',hclose⟩
  have hlast := (he₁ hh τ hτ hF T x ξ out h₁ h₂ hpass).1
  have hident : (CutOrder.follow ha (back mask P₀) i).prod u = (mask j).multiplier out := by
    change (CutOrder.follow ha (back (fun a => F.G.m z (w a))
      (Y.passes Z hc hd K h S)) i).prod u = _
    rw [← course_back F.G Z hc hd K z h w ha i,hI,course_last,previous_next]
    rfl
  change ‖((F.place z hF).barriers S w (previous j) * P₀ j)
    ((CutOrder.follow ha (back mask P₀) i).prod u)‖ ≤ _
  rw [hident]
  exact hlast

end Polygon.Transfer.NormalForm.Sectors.Mesh
