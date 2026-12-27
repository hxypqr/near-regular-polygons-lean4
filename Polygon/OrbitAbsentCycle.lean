import Polygon.OrbitAbsentFlight

/-! # At most three exceptional steps in one traversal of a hexagon circuit -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Cone.Slab CornerRate Shear Shear.Billiard Ray
open scoped Classical
variable {R : Body} {L ℓ : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
namespace HexCurve
variable {p q x y v : Plane} {e j : Fin 6} {f g : ℝ → Plane} {a b d t : ℝ}

variable {D : Circuit 6 3}
set_option maxHeartbeats 600000

theorem Follows.unique (h : Follows R D L f) (h' : Follows R D L g) : f = g := by
  obtain ⟨u,hu,rfl⟩ := h.route
  obtain ⟨v,hv,rfl⟩ := h'.route
  have he : u = v := by
    funext i
    obtain ⟨f,hf,hf'⟩ := hu i
    obtain ⟨g,hg,hg'⟩ := hv i
    rw [hf',hg',hf.unique hg]
  rw [he]

/-- Between any two nearby samples, either there is an ordinary flight
or one of the three cyclic corner times lies in the half-open interval. -/
def ThreeBreaks (f : ℝ → Plane) (L d : ℝ) :=
  ∃ Q : Fin 3 → ℝ, (∀ j, Q j ∈ Ioc 0 L) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L+L → t-s < d →
      ¬ Ordinary (glue f f L s) (glue f f L t) (t-s) →
      ∃ j, Q j ∈ Ico s t ∨ Q j + L ∈ Ico s t

theorem Follows.three (hR : Regular 6 R) (h : Follows R D L f) :
    ∀ᶠ d in 𝓝 (0:ℝ), ThreeBreaks f L d := by
  have hL := h.length
  rw [totalLength,Fin.sum_univ_three] at hL
  obtain ⟨g,hg,rfl⟩ := h.route
  obtain ⟨d₀,h₀,hg₀⟩ := (hg 0).short hR
  obtain ⟨d₁,h₁,hg₁⟩ := (hg 1).short hR
  obtain ⟨d₂,h₂,hg₂⟩ := (hg 2).short hR
  let a := (D.legs 0).length 0
  let b := (D.legs 1).length 0
  have ha : 0 < a := D.length_pos 0
  have hb : 0 < b := D.length_pos 1
  have hc : 0 < (D.legs 2).length 0 := D.length_pos 2
  change a+b+(D.legs 2).length 0 = L at hL
  let Q : Fin 3 → ℝ := ![a,a+b,L]
  have hQ : ∀ j, Q j ∈ Ioc 0 L := by
    intro j
    fin_cases j <;> simp [Q] <;> try constructor
    all_goals linarith
  filter_upwards [eventually_lt_nhds h₀,eventually_lt_nhds h₁,eventually_lt_nhds h₂]
    with d hd₀ hd₁ hd₂
  change ∀ s t : ℝ, 0 ≤ s → t ≤ b → s ≤ t → t-s < d₁ →
    Ordinary (g 1 s) (g 1 t) ((t-s)*1) at hg₁
  have he (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) (hd : t-s < d)
      (ho : ¬ Ordinary (cycle D g s) (cycle D g t) (t-s)) : ∃ j, Q j ∈ Ico s t := by
    change ¬ Ordinary (glue (glue (g 0) (g 1) a) (g 2) (a+b) s)
      (glue (glue (g 0) (g 1) a) (g 2) (a+b) t) (t-s) at ho
    by_cases ht' : t ≤ a+b
    · simp only [glue,if_pos ht',if_pos (hst.trans ht')] at ho
      by_cases ht'' : t ≤ a
      · rw [if_pos ht'',if_pos (hst.trans ht'')] at ho
        exact False.elim (ho (by simpa using hg₀ s t hs ht'' hst (hd.trans hd₀)))
      by_cases hs' : s ≤ a
      · exact ⟨0,hs',not_le.mp ht''⟩
      rw [if_neg ht'',if_neg hs'] at ho
      exact False.elim (ho (by simpa only [sub_sub_sub_cancel_right,mul_one] using hg₁ (s-a) (t-a) (by linarith) (by linarith) (by linarith) (by linarith)))
    by_cases hs' : s ≤ a+b
    · exact ⟨1,hs',not_le.mp ht'⟩
    simp only [glue,if_neg ht',if_neg hs'] at ho
    exact False.elim (ho (by simpa only [sub_sub_sub_cancel_right,mul_one] using hg₂ (s-(a+b)) (t-(a+b)) (by linarith) (by linarith) (by linarith) (by linarith)))
  refine ⟨Q,hQ,?_⟩
  intro s t hs hst ht hd ho
  by_cases ht' : t ≤ L
  · rw [glue,glue,if_pos ht',if_pos (hst.trans ht')] at ho
    obtain ⟨j,hj⟩ := he s t hs hst ht' hd ho
    exact ⟨j,.inl hj⟩
  by_cases hs' : s ≤ L
  · exact ⟨2,.inl ⟨hs',not_le.mp ht'⟩⟩
  rw [glue,glue,if_neg ht',if_neg hs'] at ho
  obtain ⟨j,hj,hj'⟩ := he (s-L) (t-L) (by linarith) (by linarith)
    (by linarith) (by linarith) (by simpa only [sub_sub_sub_cancel_right] using ho)
  exact ⟨j,.inr ⟨by linarith,by linarith⟩⟩

/-- A common positive radius before the choice of subdivision or erasures. -/
theorem family_radius (hR : Regular 6 R) (j : Fin 12) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, ∀ f,
      Follows R ((Hexagon.Physical.family (trials_pos j)).circuits i)
        (baseLength (trials j)) f → ThreeBreaks f (baseLength (trials j)) d := by
  obtain ⟨g,hg⟩ := family_curves hR j
  obtain ⟨d,hd,he⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((eventually_all.mpr fun i => (hg i).three hR).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,hd,fun i f hf => (hg i).unique hf ▸ he i⟩

end HexCurve
end Polygon.Transfer.NormalForm.Sectors
