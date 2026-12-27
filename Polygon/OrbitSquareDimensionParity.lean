import Mathlib

/-! # A simultaneous sign change

If a symmetry fixes the coefficient algebra and negates two variables,
the fixed part is generated over that algebra by the two squares and
their product. No algebraic independence is needed.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad

variable {V : Type}

def fixed (g : V → V) (f : V → ℝ) := ∀ t, f (g t) = f t

lemma fixed_adjoin {g : V → V} {S : Set (V → ℝ)} (hS : ∀ f ∈ S, fixed g f)
    {f : V → ℝ} (hf : f ∈ Algebra.adjoin ℝ S) : fixed g f := by
  induction hf using Algebra.adjoin_induction with
  | mem a ha => exact hS a ha
  | algebraMap _ => exact fun _ => rfl
  | add _ _ _ _ ha hb => intro t; rw [Pi.add_apply,Pi.add_apply,ha t,hb t]
  | mul _ _ _ _ ha hb => intro t; rw [Pi.mul_apply,Pi.mul_apply,ha t,hb t]

lemma sign_decomp (x y : V → ℝ) (S : Set (V → ℝ)) (R : Subalgebra ℝ (V → ℝ))
    (hs : S ⊆ R) (hx : x^2 ∈ R) (hy : y^2 ∈ R) (hxy : x*y ∈ R)
    {f : V → ℝ} (hf : f ∈ Algebra.adjoin ℝ (insert x (insert y S))) :
    ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, f = a + b*x + c*y := by
  induction hf using Algebra.adjoin_induction with
  | mem d hd =>
    rcases hd with rfl | rfl | hd
    · exact ⟨0,R.zero_mem,1,R.one_mem,0,R.zero_mem,by ring⟩
    · exact ⟨0,R.zero_mem,0,R.zero_mem,1,R.one_mem,by ring⟩
    · exact ⟨d,hs hd,0,R.zero_mem,0,R.zero_mem,by ring⟩
  | algebraMap d => exact ⟨_,R.algebraMap_mem d,0,R.zero_mem,0,R.zero_mem,by ring⟩
  | add _ _ _ _ h k =>
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := h
    obtain ⟨d,hd,e,he,g,hg,rfl⟩ := k
    exact ⟨_,R.add_mem ha hd,_,R.add_mem hb he,_,R.add_mem hc hg,by ring⟩
  | mul _ _ _ _ h k =>
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := h
    obtain ⟨d,hd,e,he,g,hg,rfl⟩ := k
    refine ⟨a*d + (b*e)*x^2 + (c*g)*y^2 + (b*g+c*e)*(x*y),?_,
      a*e+b*d,?_,a*g+c*d,?_,by ring⟩
    · exact R.add_mem (R.add_mem (R.add_mem (R.mul_mem ha hd)
        (R.mul_mem (R.mul_mem hb he) hx)) (R.mul_mem (R.mul_mem hc hg) hy))
        (R.mul_mem (R.add_mem (R.mul_mem hb hg) (R.mul_mem hc he)) hxy)
    · exact R.add_mem (R.mul_mem ha he) (R.mul_mem hb hd)
    · exact R.add_mem (R.mul_mem ha hg) (R.mul_mem hc hd)

theorem eliminate (g : V → V) (x y : V → ℝ) (S : Set (V → ℝ))
    (hx : ∀ t, x (g t) = -x t) (hy : ∀ t, y (g t) = -y t)
    (hs : ∀ a ∈ S, fixed g a) {f : V → ℝ}
    (hf : f ∈ Algebra.adjoin ℝ (insert x (insert y S))) (h : fixed g f) :
    f ∈ Algebra.adjoin ℝ (insert (x^2) (insert (y^2) (insert (x*y) S))) := by
  let T := insert (x^2) (insert (y^2) (insert (x*y) S))
  have hT : ∀ a ∈ T, fixed g a := by
    rintro a (rfl|rfl|rfl|ha)
    · intro t; simp [hx]
    · intro t; simp [hy]
    · intro t; simp [hx,hy]
    · exact hs a ha
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := sign_decomp x y S (Algebra.adjoin ℝ T)
    (fun z hz => Algebra.subset_adjoin (by simp [T,hz]))
    (Algebra.subset_adjoin (by simp [T])) (Algebra.subset_adjoin (by simp [T]))
    (Algebra.subset_adjoin (by simp [T])) hf
  suffices a + b*x + c*y = a by rw [this]; exact ha
  funext t
  have he := h t
  simp only [Pi.add_apply,Pi.mul_apply,fixed_adjoin hT ha t,fixed_adjoin hT hb t,
    fixed_adjoin hT hc t,hx,hy] at he ⊢
  linarith

end OrbitFactor.Quad
end Polygon
