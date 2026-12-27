import Polygon.OrbitShearRayRoute

/-! A physical marked leg is equivalent to an explicit finite test
on its supporting sides. Distinct words cannot give the same marked
outgoing vector from the same vertex when both pass the test. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {x : space n} {K : Body}

def velocity (L : Leg n) (x : space n) :=
  unfolded L.finish L.word x - point L.start x

def Accepts (L : Leg n) (x : space n) : Prop :=
  Pass x (point L.start x) (velocity L x) L.word ∧
    (L.word = [] → clear x (point L.start x) (point L.finish x))

def Trajectory (K : Body) (L : Leg n) (x : space n) : Prop :=
  Trip x K (point L.finish x) (point L.start x) (velocity L x) 1 L.word

lemma Trip.clear_end {p v q : Plane} {t : ℝ} (H : Arena x K)
    (h : Trip x K q p v t []) (hp : p ∈ K.pts) : clear x p q := by
  cases h with
  | stop hf he hq =>
    intro i
    rcases ((H.inside _).mp hp i).eq_or_lt with hl|hl
    · right
      have ht := (H.strict _).mp (hf.inside (t/2) ⟨by linarith [hf.pos],by linarith [hf.pos]⟩) i
      rw [← he,line,map_add,map_smul,smul_eq_mul]
      rw [line,map_add,map_smul,smul_eq_mul] at ht
      linarith
    · exact .inl hl

theorem test (H : Arena x K) (L : Leg n) : Trajectory K L x ↔ Accepts L x := by
  constructor
  · intro h
    have ht : Trip x K _ _ _ _ _ := h
    refine ⟨ht.pass H,fun he => ?_⟩
    rw [he] at ht
    exact ht.clear_end H (H.vertex_mem _)
  · rintro ⟨hw,he⟩
    refine trip_of_pass H (H.vertex _) (H.vertex_frontier _)
      (.inl ⟨H.vertex _,one_pos,he⟩) hw ?_
    rw [line,one_smul,velocity,moved_endpoint]
    abel

theorem realized (H : Arena x K) {L : Leg n} (h : Accepts L x) :
    Realized H.table (point L.start x) (velocity L x) L.word :=
  Trip.realized ((test H L).mpr h) H

lemma Arena.injective (H : Arena x K) : Function.Injective (fun i => point i x) := by
  intro i j he
  change point i x = point j x at he
  by_contra h
  have hj : j = i+1 := by
    by_contra hj
    have hi := (H.ends i).1
    rw [he] at hi
    exact (H.oriented.off i j (Ne.symm h) hj).ne hi
  subst j
  have h₁ : i+1 ≠ i-1 := by simpa using (H.successive (i-1)).2
  have h₂ : i+1 ≠ i-1+1 := by simpa using (H.successive i).1
  have ha : face x (i-1) (point i x) = 1 := by simpa using (H.ends (i-1)).2
  rw [he] at ha
  exact (H.oriented.off _ _ h₁ h₂).ne ha

lemma move_injective (x : space n) (l : List (Fin n)) : Function.Injective (move x l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons i l ih =>
    have h : Function.LeftInverse (reflectSide i x) (reflectSide i x) := fun _ => bounce_twice _ _ _
    exact h.injective.comp ih

lemma unique (H : Arena x K) {L L' : Leg n} (h : Accepts L x) (h' : Accepts L' x)
    (hs : L.start = L'.start) (hv : velocity L x = velocity L' x) : L = L' := by
  have hr := realized H h
  rw [hs,hv] at hr
  have hw := hr.unique (realized H h')
  rw [velocity,velocity,moved_endpoint,moved_endpoint,hs,hw,sub_left_inj] at hv
  have he : L.finish = L'.finish := H.injective (move_injective x _ hv)
  cases L
  cases L'
  simp only at hs he hw
  congr

end Polygon.Transfer.Shear.Billiard
