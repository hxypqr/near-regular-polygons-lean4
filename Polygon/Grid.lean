import Mathlib

/-! The simplex interpolation step in Section 6. We use a coordinate-free
polynomial representation by sums and products of linear forms. The shifts
need not be independent. -/
noncomputable section
open Polynomial Set
namespace Polygon.Grid
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Polynomials in linear forms of total degree at most d. -/
inductive Degree : ℕ → (V → ℝ) → Prop
  | const (d : ℕ) (b : ℝ) : Degree d (fun _ => b)
  | add {d f g} : Degree d f → Degree d g → Degree d (fun x => f x + g x)
  | scale {d f} (b : ℝ) : Degree d f → Degree d (fun x => b * f x)
  | mul {d f} (L : V →ₗ[ℝ] ℝ) : Degree d f → Degree (d+1) (fun x => L x * f x)

variable {d : ℕ} {f : V → ℝ}

lemma Degree.increase (h : Degree d f) : Degree (d+1) f := by
  induction h with
  | const _ b => exact .const _ b
  | add _ _ i j => exact .add i j
  | scale b _ i => exact .scale b i
  | mul L _ i => exact .mul L i

lemma Degree.line (h : Degree d f) (x v : V) :
    ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = f (x + t • v) := by
  induction h with
  | const _ b => exact ⟨C b, by simp⟩
  | add _ _ i j =>
    obtain ⟨p, hp⟩ := i
    obtain ⟨q, hq⟩ := j
    exact ⟨p + q, by simp [hp, hq]⟩
  | scale b _ i =>
    obtain ⟨p, hp⟩ := i
    exact ⟨C b * p, by simp [hp]⟩
  | mul L _ i =>
    obtain ⟨p, hp⟩ := i
    exact ⟨(C (L x) + X * C (L v)) * p, by intro t; simp [hp]; exact Or.inl (mul_comm _ _)⟩

lemma Degree.diff (h : Degree d f) (v : V) :
    (d = 0 → ∀ x, f (x+v) = f x) ∧
    Degree (d-1) (fun x => f (x+v) - f x) := by
  induction h with
  | const d b => exact ⟨by simp, by simp only [sub_self]; exact .const _ _⟩
  | add _ _ i j =>
    refine ⟨fun h x => by simp only [i.1 h, j.1 h], ?_⟩
    simp_rw [add_sub_add_comm]
    exact .add i.2 j.2
  | scale b _ i =>
    refine ⟨fun h x => by simp only [i.1 h], ?_⟩
    simp_rw [← mul_sub]
    exact .scale b i.2
  | @mul d f L h i =>
    refine ⟨by simp, ?_⟩
    simp only [Nat.add_sub_cancel]
    cases d with
    | zero =>
      simp_rw [i.1 rfl, map_add, add_mul, add_sub_cancel_left]
      exact .scale (L v) h
    | succ d =>
      have hd : Degree d (fun x => f (x+v) - f x) := i.2
      have p := Degree.add (.mul L hd) (.scale (L v) (Degree.add hd.increase h))
      convert p using 1
      funext x
      rw [map_add]
      ring

lemma Degree.propagate (h : Degree d f) {x v : V}
    (hp : ∀ k : ℕ, f (x + (k:ℝ) • v) = f x) (r : ℝ) :
    f (x + r • v) = f x := by
  obtain ⟨p, hq⟩ := h.line x v
  have eq : p = C (f x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_setOf_eq, hq, hp, eval_C]
  rw [← hq, eq, eval_C]

/-- A list is the multiset of selected mirror shifts from the d independent
copies of each grid. Its length is the sum of the nonnegative multiplicities. -/
theorem simplex (h : Degree d f) {p : V} {S : Set V}
    (grid : ∀ l : List V, l.length ≤ d → (∀ w ∈ l, w ∈ S) → f (p + l.sum) = 0) :
    ∀ z ∈ Submodule.span ℝ S, f (p + z) = 0 := by
  have hp : f p = 0 := by simpa using grid [] (by simp) (by simp)
  induction d generalizing f with
  | zero =>
    exact fun z _ => ((h.diff z).1 rfl p).trans hp
  | succ d ih =>
    let W := Submodule.span ℝ S
    have single (w : V) (hw : w ∈ S) (z : V) (hz : z ∈ W) :
        f (p + z + w) = f (p + z) := by
      apply sub_eq_zero.mp
      apply ih (f := fun x => f (x+w) - f x) (h.diff w).2 _ _ z hz
      · intro l hl hs
        have eq := grid (w :: l) (by simp [hl]) (by simpa using And.intro hw hs)
        simp only [List.sum_cons] at eq
        rw [add_assoc, add_comm l.sum w, eq, grid l (by omega) hs, sub_self]
      · exact sub_eq_zero.mpr (by simpa using (grid [w] (by simp) (by simpa)).trans hp.symm)
    have mult (w : V) (hw : w ∈ S) (z : V) (hz : z ∈ W) (r : ℝ) :
        f (p + z + r • w) = f (p + z) := by
      apply h.propagate
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
        apply Eq.trans _ ihk
        rw [add_assoc p z, single w hw _ (W.add_mem hz
          (W.smul_mem _ (Submodule.subset_span hw)))]
    have all (x : V) (hx : x ∈ W) : ∀ (z : V), z ∈ W → ∀ r : ℝ,
        f (p + z + r • x) = f (p + z) := by
      change x ∈ Submodule.span ℝ S at hx
      induction hx using Submodule.span_induction with
      | mem w hw => exact mult w hw
      | zero => simp
      | add x y hx _ ix iy =>
        intro z hz r
        rw [smul_add, ← add_assoc, add_assoc p z, iy _ (W.add_mem hz (W.smul_mem r hx)),
          ← add_assoc, ix z hz]
      | smul a x _ ix =>
        intro z hz r
        rw [← mul_smul, ix z hz]
    intro z hz
    simpa [hp] using all z hz 0 W.zero_mem 1

/-- Includes the even case where the mirror shifts miss one direction.
The closing chord supplies p, and homogeneity fills the remaining hyperplane. -/
theorem homogeneous (h : Degree d f) {p : V} {S : Set V}
    (hd : ∀ (r : ℝ) (x : V), f (r • x) = r^d * f x)
    (hspan : Submodule.span ℝ (insert p S) = ⊤)
    (grid : ∀ l : List V, l.length ≤ d → (∀ w ∈ l, w ∈ S) → f (p + l.sum) = 0) :
    ∀ x, f x = 0 := by
  have vanish := simplex h grid
  intro x
  have hx : x ∈ Submodule.span ℝ (insert p S) := by rw [hspan]; exact Submodule.mem_top
  rw [Submodule.span_insert] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hz (r : ℝ) (hr : r ≠ 0) : f (r • p + v) = 0 := by
    have h0 := vanish (r⁻¹ • v) ((Submodule.span ℝ S).smul_mem _ hv)
    rw [show r • p + v = r • (p + r⁻¹ • v) by rw [smul_add, smul_inv_smul₀ hr],
      hd, h0, mul_zero]
  obtain ⟨q, hq⟩ := h.line v p
  have hzero : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro r hr
    change q.eval r = 0
    rw [hq, add_comm, hz r (ne_of_gt hr)]
  rw [add_comm, ← hq, hzero, eval_zero]

end Polygon.Grid
