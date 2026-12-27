import Polygon.OrbitSpatialForcingTransport

/-! # Exact splitting of a physical ray

The prefix includes every reflection at the cutting time. In particular
a positive remaining duration starts with an inward velocity at every
active side and needs no preliminary change of sheet. -/

noncomputable section
namespace Polygon.Transfer.Shear.Billiard.PhysicalSweep
open Set Real OrbitMark Transfer.Ray Angular
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p v x d y u : Plane} {t a s : ℝ} {w l : List (Fin n)}

private lemma next_line (p v : Plane) (a b : ℝ) :
    line (line p v a) v b = line p v (a+b) := by
  rw [line,line,line,add_smul,add_assoc]

private lemma rest (p v : Plane) (a b : ℝ) :
    line (line p v a) v (b-a) = line p v b := by
  rw [next_line,show a+(b-a) = b by ring]

private lemma remaining_inside
    (hi : ∀ r ∈ Ioo 0 t, line p v r ∈ interior K.pts) (ha : 0 ≤ a) :
    ∀ r ∈ Ioo 0 (t-a), line (line p v a) v r ∈ interior K.pts := by
  intro r hr
  rw [next_line]
  exact hi _ ⟨add_pos_of_nonneg_of_pos ha hr.1,by linarith [hr.2]⟩

theorem split (h : PhysicalSweep z K p v t w y u) (ha : 0 ≤ a) (hat : a ≤ t) :
    ∃ (f l : List (Fin n)) (q d : Plane), w = f ++ l ∧
      PhysicalSweep z K p v a f q d ∧ PhysicalSweep z K q d (t-a) l y u := by
  induction h generalizing a with
  | @straight p v t ht hp hi he =>
    have hq : line p v a ∈ K.pts := by
      rcases ha.eq_or_lt with e|e
      · simpa [←e,line] using hp
      rcases hat.eq_or_lt with e'|e'
      · exact e'.symm ▸ he
      exact interior_subset (hi _ ⟨e,e'⟩)
    refine ⟨[],[],_,_,rfl,.straight ha hp (fun r hr => hi r ⟨hr.1,hr.2.trans_le hat⟩) hq,?_⟩
    have hx := PhysicalSweep.straight (z:=z) (sub_nonneg.mpr hat) hq (remaining_inside hi ha)
      (by rw [rest]; exact he)
    rwa [rest] at hx
  | @step p v y u t r i l hf hp he tail ih =>
    rcases lt_or_ge a r with har|hra
    · have hq : line p v a ∈ K.pts := by
        rcases ha.eq_or_lt with e|e
        · simpa [←e,line] using hp
        exact interior_subset (hf.inside _ ⟨e,har⟩)
      have hg : Flight K (line p v a) v (r-a) := by
        refine ⟨sub_pos.mpr har,remaining_inside hf.inside ha,?_⟩
        rw [rest]
        exact hf.ends
      refine ⟨[],i::l,_,_,rfl,.straight ha hp (fun b hb => hf.inside b
        ⟨hb.1,hb.2.trans har⟩) hq,.step hg hq ?_ ?_⟩
      · rw [rest]
        exact he
      · rw [rest,show t-a-(r-a) = t-r by ring]
        exact tail
    obtain ⟨f,g,q,d,hl,hq,hd⟩ := ih (sub_nonneg.mpr hra) (sub_le_sub_right hat r)
    rw [show t-r-(a-r) = t-a by ring] at hd
    exact ⟨i::f,g,q,d,by rw [List.cons_append,hl],.step hf hp he hq,hd⟩

theorem departure (h : PhysicalSweep z K p v t w y u) (H : Arena z K)
    (ht : 0 < t) : Departure z K p v := by
  have he : p ∈ K.pts ∧ ∃ b : ℝ, 0 < b ∧ line p v b ∈ interior K.pts := by
    cases h with
    | straight _ hp hi _ => exact ⟨hp,_,half_pos ht,hi _ ⟨half_pos ht,half_lt_self ht⟩⟩
    | step hf hp _ _ =>
      exact ⟨hp,_,half_pos hf.pos,hf.inside _ ⟨half_pos hf.pos,half_lt_self hf.pos⟩⟩
  obtain ⟨hp,b,hb,hi⟩ := he
  refine ⟨hp,fun i => ?_⟩
  have hh := (H.strict _).mp hi i
  rw [line,map_add,map_smul,smul_eq_mul] at hh
  by_cases h' : face z i p < 1
  · exact .inl h'
  right
  by_contra! h''
  exact h' ((le_add_of_nonneg_right (mul_nonneg hb.le h'')).trans_lt hh)

theorem speed (h : PhysicalSweep z K p v t w y u) : ‖u‖ = ‖v‖ := by
  induction h with
  | straight => rfl
  | step _ _ _ _ ih => rw [ih,mirror_speed]

theorem direct (h : PhysicalSweep z K p v t w y u) (H : Arena z K)
    (ht : 0 < t) (hv : ‖v‖ = 1) {b : ℝ} (hb : 0 < b) :
    Lift z K p (b • v) [] p v := by
  have he : ‖b • v‖ = b := by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hb.le]
  have hu : unitDir (b • v) = v := by rw [unitDir,he,inv_smul_smul₀ hb.ne']
  have hd := h.departure H ht
  rw [← hu] at hd
  have hj := Lift.direct hd (norm_pos_iff.mp (he.symm ▸ hb : 0 < ‖b • v‖))
  rwa [hu] at hj

private lemma join_inside (h₁ : ∀ r ∈ Ioo 0 a, line p v r ∈ interior K.pts)
    (h₂ : ∀ r ∈ Ioo 0 s, line (line p v a) v r ∈ interior K.pts) :
    ∀ r ∈ Ioo 0 (a+s), line p v r ∈ interior K.pts := by
  intro r hr
  rcases lt_trichotomy r a with h|rfl|h
  · exact h₁ r ⟨hr.1,h⟩
  · have hs : 0 < s := by linarith [hr.2]
    let b := min r s / 2
    have hb : 0 < b := half_pos (lt_min hr.1 hs)
    have hb' := half_lt_self (lt_min hr.1 hs)
    have hL := h₁ (r-b) ⟨sub_pos.mpr (hb'.trans_le (min_le_left _ _)),sub_lt_self _ hb⟩
    have hR := h₂ b ⟨hb,hb'.trans_le (min_le_right _ _)⟩
    have he := K.convex.interior hL hR (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    convert he using 1
    unfold line
    module
  · rw [← rest p v a r]
    exact h₂ _ ⟨sub_pos.mpr h,by linarith [hr.2]⟩

/-- Concatenate two physical sweeps with matching velocity, merging
their adjacent free-flight portions. -/
theorem append (h : PhysicalSweep z K p v a w x d) (k : PhysicalSweep z K x d s l y u) :
    PhysicalSweep z K p v (a+s) (w++l) y u := by
  induction h with
  | @straight p v a ha hp hi he =>
    rw [List.nil_append]
    cases k with
    | straight hs _ hj hy =>
      rw [next_line] at hy ⊢
      exact .straight (add_nonneg ha hs) hp (join_inside hi hj) hy
    | @step _ _ _ _ _ r i l hf _ hj tail =>
      have hg : Flight K p v (a+r) := by
        refine ⟨add_pos_of_nonneg_of_pos ha hf.pos,join_inside hi hf.inside,?_⟩
        rw [← next_line]
        exact hf.ends
      rw [next_line] at hj tail
      exact .step hg hp hj (by rwa [add_sub_add_left_eq_sub])
  | @step p v x d a r i w hf hp hj tail ih =>
    rw [List.cons_append]
    exact .step hf hp hj (by rw [show a+s-r = a-r+s by ring]; exact ih k)

/-- Every point of the second segment inherits the flat-disk certificate
at the corresponding time of the original sweep. -/
theorem flat_after (h : PhysicalSweep z K p v a w x d)
    (k : PhysicalSweep z K x d s l y u) (H : Arena z K) {ρ T : ℝ} (ht : a+s ≤ T)
    (hf : ∀ r ∈ Icc (0:ℝ) T, ∃ j q e, PhysicalSweep z K p v r j q e ∧ FlatDisk z K q ρ) :
    ∀ r ∈ Icc (0:ℝ) s, ∃ j q e, PhysicalSweep z K x d r j q e ∧ FlatDisk z K q ρ := by
  intro r hr
  obtain ⟨j,_,q,e,_,hq⟩ := k.prefix hr.1 hr.2
  obtain ⟨_,_,_,hg,hg'⟩ := hf (a+r) ⟨add_nonneg h.sweep.nonnegative hr.1,
    (add_le_add_right hr.2 a).trans ht⟩
  exact ⟨j,q,e,hq,((h.append hq).unique_position H hg).1.symm ▸ hg'⟩

end Polygon.Transfer.Shear.Billiard.PhysicalSweep
