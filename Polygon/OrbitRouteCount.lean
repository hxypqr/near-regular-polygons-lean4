import Polygon.OrbitRouteBetween

/-! # All marked fronts in a stationary configuration really count -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis
open Cone Cone.Slab
variable {n k m l : ℕ} [NeZero n] {K : Body}
    {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ}
    (C : CornerPlan e T X)

lemma cut_iff (G : Tail.Fan.NormalData K (0:space n))
    (h : C.Located K) (i : Fin (k+1)) :
    i ∈ C.cuts ↔ cornerTime 0 (e i) (X (previous i)) (X i) = T i := by
  refine ⟨fun hi => C.corner i hi,?_⟩
  intro he
  by_contra hh
  have ha : (C.image i).2 ∈ arrivals
      (readings (e i) (X (previous i)) (X i) 0 (C.image i).1) (T i) :=
    (Finset.mem_sigma.mp (C.direct i hh)).2
  obtain ⟨hv,ht⟩ := (mem_arrivals (x:=readings (e i) (X (previous i)) (X i) 0 (C.image i).1)
    (sub_pos.mpr (G.gap (e i)).2) _).mp ha
  have hs := image_short (norm_pos_iff.mpr (frame_nonzero 0 (e i) (h.off (previous i) _)))
    (norm_pos_iff.mpr (frame_nonzero 0 (e i) (h.off i _))) hv
  rw [cornerTime,←point_lens,←point_lens] at he
  exact hs.ne (ht.trans he.symm)

variable [NeZero m] {h₅ : 5 ≤ n} {hK : Regular n K} {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin l → Order n m (Fin m)} (I : IsolatedWindow h₅ hK S O)

omit [NeZero m] in
include hK in
theorem nonempty (hm : 3 ≤ m) (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = ∑ j, S.length j)
    (h : C.Located K) (hv : ¬C.Varies K) : C.cuts.Nonempty := by
  by_contra hh
  have hn : 3 ≤ n := by omega
  have G := (Tail.Fan.normal_data hn hK).self_of_nhds
  rw [regular_zero hn hK] at G
  have he (i) : i ∉ C.cuts := fun hi => hh ⟨i,hi⟩
  have H : TimedLoop 0 K X (developments e C.image) T := by
    refine ⟨ht,h.inside,h.off,fun _ => flightWord_short ..,?_,?_⟩
    · intro i
      rw [← previous_sub]
      exact (route_data h₅ G (h.inside _) (h.inside _) (h.off _ _) (h.off _ _) (ht i)
        _ _ (Finset.mem_sigma.mp (C.direct i (he i))).2).1
    intro i
    have hc := C.critical hv i
    rw [before,after,if_neg (he i),if_neg (he (i+1)),previous_sub] at hc
    have hw (p : Plane) : broken (Path.iso 0 (developments e C.image i).reverse (X (i-1)))
        (Path.iso 0 (developments e C.image (i+1)) (X (i+1))) p =
        dist (Path.iso 0 (developments e C.image i) p) (X (i-1)) +
        dist (Path.iso 0 (developments e C.image (i+1)) (X (i+1))) p := by
      rw [broken,dist_comm p (Path.iso 0 (developments e C.image (i+1)) _),
        dist_eq_norm,reverse_length,←dist_eq_norm]
    rw [funext hw] at hc
    exact hc
  obtain ⟨u,_,hu⟩ := H.unfold_return (regular hn hK) G
  exact selected_not_doubled h₅ S hm u (hu.trans hs)

include I in
theorem count (hm : 3 ≤ m) (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = ∑ j, S.length j)
    (h : C.Located K) (hv : ¬C.Varies K) : m ≤ C.cuts.card := by
  haveI : NeZero C.cuts.card := ⟨(Finset.card_pos.mpr (C.nonempty (hK:=hK) hm ht hs h hv)).ne'⟩
  have hc : C.cuts.card = C.cuts.card := rfl
  apply I.count (a:=label hc) (b:=fun i => label hc (i+1)) (arc hc h hv)
  rw [duration hc,hs,sub_self,abs_zero]
  exact I.positive

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
