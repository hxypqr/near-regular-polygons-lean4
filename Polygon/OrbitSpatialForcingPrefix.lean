import Polygon.OrbitRouteMovingMatch

/-! # Stability of the physical reflection word near an arbitrary time

A nearby prefix has the same letters, except possibly for the side
through the reference point. The size of this neighborhood need not
be uniform. In particular no lower bound on the incidence angle occurs. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set Filter Topology OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p v x y u : Plane} {s t T : ℝ} {i : Fin n} {w l : List (Fin n)}

namespace PhysicalSweep

lemma before_hit (hf : Flight K p v s) (hp : p ∈ K.pts) (ht : t ∈ Icc 0 s) :
    PhysicalSweep z K p v t [] (line p v t) v := by
  refine .straight ht.1 hp (fun r hr => hf.inside r ⟨hr.1,hr.2.trans_le ht.2⟩) ?_
  rcases ht.1.eq_or_lt with he|he
  · simpa [← he,line] using hp
  rcases ht.2.eq_or_lt with hu|hu
  · rw [hu]
    simpa only [K.compact.isClosed.closure_eq] using hf.ends.1
  exact interior_subset (hf.inside t ⟨he,hu⟩)

lemma short_prefix (h : PhysicalSweep z K p v T w y u) :
    ∀ᶠ s : ℝ in 𝓝 0, s ∈ Icc 0 T → PhysicalSweep z K p v s [] (line p v s) v := by
  cases h with
  | straight h hp hi he =>
    filter_upwards with s hs
    obtain ⟨f,l,q,d,hh,hq⟩ := (PhysicalSweep.straight (z:=z) h hp hi he).prefix hs.1 hs.2
    have hf := (List.append_eq_nil_iff.mp hh.symm).1
    subst f
    cases hq with
    | straight => exact .straight hs.1 hp (fun a ha => hi a ⟨ha.1,ha.2.trans_le hs.2⟩) (by assumption)
  | step hf hp _ _ =>
    filter_upwards [eventually_le_nhds hf.pos] with s hs ht
    exact before_hit hf hp ⟨ht.1,hs⟩

theorem local_prefix (h : PhysicalSweep z K p v T w y u) (ht : t ∈ Icc 0 T) :
    ∃ (f : List (Fin n)) (x d : Plane), PhysicalSweep z K p v t f x d ∧
      ∀ᶠ s : ℝ in 𝓝 t, s ∈ Icc 0 T →
        ∃ (l : List (Fin n)) (q e : Plane), PhysicalSweep z K p v s l q e ∧ SameAt z x f l := by
  induction h generalizing t with
  | @straight p v T hT hp hi he =>
    have h' (a : ℝ) (ha : a ∈ Icc 0 T) : PhysicalSweep z K p v a [] (line p v a) v := by
      refine .straight ha.1 hp (fun r hr => hi r ⟨hr.1,hr.2.trans_le ha.2⟩) ?_
      rcases ha.1.eq_or_lt with hh|hh
      · simpa [← hh,line] using hp
      rcases ha.2.eq_or_lt with hu|hu
      · exact hu.symm ▸ he
      exact interior_subset (hi a ⟨hh,hu⟩)
    exact ⟨[],_,_,h' _ ht,Eventually.of_forall fun s hs => ⟨[],_,_,h' _ hs,.inl rfl⟩⟩
  | @step p v y u T a j l hf hp hj htail ih =>
    rcases lt_trichotomy t a with hh|rfl|hh
    · refine ⟨[],_,_,before_hit hf hp ⟨ht.1,hh.le⟩,?_⟩
      filter_upwards [eventually_le_nhds hh] with s hs hs'
      exact ⟨[],_,_,before_hit hf hp ⟨hs'.1,hs⟩,.inl rfl⟩
    · refine ⟨[],_,_,before_hit hf hp ⟨hf.pos.le,le_rfl⟩,?_⟩
      have hu : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
        simpa using (continuousAt_id (x:=t)).tendsto.sub_const t
      filter_upwards [hu.eventually htail.short_prefix] with s hs hs'
      by_cases he : s ≤ t
      · exact ⟨[],_,_,before_hit hf hp ⟨hs'.1,he⟩,.inl rfl⟩
      exact ⟨[j],_,_,.step hf hp hj (hs ⟨sub_nonneg.mpr (le_of_not_ge he),
        sub_le_sub_right hs'.2 t⟩),.inr ⟨j,hj,.inr rfl⟩⟩
    obtain ⟨f,x,d,hf',hu⟩ := ih ⟨sub_nonneg.mpr hh.le,sub_le_sub_right ht.2 a⟩
    refine ⟨j::f,x,d,.step hf hp hj hf',?_⟩
    have hv : Tendsto (fun s : ℝ => s-a) (𝓝 t) (𝓝 (t-a)) :=
      (continuousAt_id (x:=t)).tendsto.sub_const a
    filter_upwards [hv.eventually hu,eventually_ge_nhds hh] with s hs hs' hn
    obtain ⟨k,q,e,hk,hq⟩ := hs ⟨sub_nonneg.mpr hs',sub_le_sub_right hn.2 a⟩
    exact ⟨j::k,q,e,.step hf hp hj hk,hq.append [j]⟩

end PhysicalSweep
end Polygon.Transfer.Shear.Billiard
