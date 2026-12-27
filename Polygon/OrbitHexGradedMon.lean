import Polygon.OrbitHexGradedModes
import Polygon.OrbitTriangleDimensionCompare

/-! The projected monomial relations. The involution agrees with
complex conjugation, and the product of two nonconstant invariants
maps to zero in the row quotient. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark OrbitFactor OrbitMetric Dihedral DihedralGroup Module Finset
open scoped ComplexConjugate

def monomial (l : W) (x : V) := (l.map (fun j => Y j x)).prod
def realMon (l : W) (x : V) := (monomial l x).re
def imagMon (l : W) (x : V) := (monomial l x).im

lemma mon_cons (i : Var) (l : W) : monomial (i::l) = ⇑(Y i) * monomial l := by
  funext x; simp [monomial]

lemma mon_append (l m : W) (x : V) : monomial (l++m) x = monomial l x * monomial m x := by
  simp [monomial]

lemma mon_twist (l : W) (x : V) : monomial (twist l) x = conj (monomial l x) := by
  induction l with
  | nil => simp [monomial,twist]
  | cons i l ih =>
    change monomial (σ i::twist l) x = _
    rw [mon_cons,mon_cons,Pi.mul_apply,Pi.mul_apply,ih,conjugate,map_mul]

lemma mon_rot (l : W) (a : Z) (x : V) :
    monomial l (ρ (r a) x) = ZMod.stdAddChar (a * weight l) * monomial l x := by
  induction l with
  | nil => simp [monomial,weight]
  | cons i l ih =>
    rw [mon_cons,Pi.mul_apply,cyclic,ih,Pi.mul_apply,show weight (i::l) = wt i + weight l by
      simp [weight],mul_add,AddChar.map_add_eq_mul,mul_comm (wt i) a]
    ring

lemma mon_ref (l : W) (x : V) : monomial l (ρ (sr 0) x) = conj (monomial l x) := by
  induction l with
  | nil => simp [monomial]
  | cons i l ih => rw [mon_cons,Pi.mul_apply,Pi.mul_apply,Y_ref,ih,map_mul]

lemma realMon_inv {l : W} (h : weight l = 0) (g : D) (x : V) :
    realMon l (ρ g x) = realMon l x := by
  cases g with
  | r a => simp [realMon,mon_rot,h]
  | sr a =>
    have he : ρ (sr a) x = ρ (sr 0) (ρ (r a) x) := by
      rw [← Module.End.mul_apply,← map_mul,sr_mul_r,zero_add]
    simp [he,realMon,mon_ref,mon_rot,h]

lemma mon_poly (l : W) : monomial l ∈ extend (polys V) := by
  induction l with
  | nil => exact (extend (polys V)).one_mem
  | cons i l ih =>
    rw [mon_cons]
    refine (extend (polys V)).mul_mem ?_ ih
    exact ⟨Algebra.subset_adjoin ⟨Complex.reCLM.toLinearMap.comp (Y i),rfl⟩,
      Algebra.subset_adjoin ⟨Complex.imCLM.toLinearMap.comp (Y i),rfl⟩⟩

lemma mon_zero {l : W} (h : l ≠ []) : realMon l 0 = 0 := by
  cases l with
  | nil => contradiction
  | cons i l => simp [realMon,mon_cons]

variable {ι : Type} [Fintype ι] (A : Invariants 6 ι)

def row (l : W) := A.presentationMap.project (realMon l)

lemma row_perm {l m : W} (h : l.Perm m) : row A l = row A m :=
  congrArg A.presentationMap.project (funext fun x => congrArg Complex.re
    ((h.map (fun j => Y j x)).prod_eq))

lemma row_twist (l : W) : row A (twist l) = row A l := by
  apply congrArg A.presentationMap.project
  funext x
  rw [realMon,mon_twist,Complex.conj_re,realMon]

lemma row_actual {l : W} (h : weight l = 0) : row A l = A.projection.project (realMon l) := by
  rw [row,A.presentationMap_project,LinearMap.comp_apply,
    reynolds_fixed (V:=V) (G:=D) ρ (realMon_inv h)]

lemma row_nonzero_weight {l : W} (h : weight l ≠ 0) : row A l = 0 := by
  have he : total (V:=V) ρ (monomial l) = 0 := by
    funext x
    rw [split_sum]
    simp only [mon_rot,← sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 6),
      h,if_false,Nat.cast_zero,zero_mul,add_zero,Pi.zero_apply]
  have ht : transfer (V:=V) ρ (realMon l) = 0 := by
    funext x
    have hp := congrArg Complex.re (congrFun he x)
    simpa only [transfer_apply,realMon,total,Complex.re_sum,Pi.zero_apply,Complex.zero_re] using hp
  rw [row,A.presentationMap_project,LinearMap.comp_apply,reynolds,LinearMap.smul_apply,ht,
    smul_zero,map_zero]

lemma flip_eq {u v : W} (hu : u ≠ []) (hv : v ≠ []) (h₁ : weight u = 0) (h₂ : weight v = 0) :
    row A (u++v) = -row A (twist u ++ v) := by
  have hi (l : W) (h : weight l = 0) : realMon l ∈ Algebra.adjoin ℝ (Set.range A.p) :=
    A.generates.2 _ (mon_poly l).1 (realMon_inv h)
  have he : A.projection.project (realMon u * realMon v) = 0 := by
    rw [Tri.projected_mul A.projection (hi _ h₁) (hi _ h₂),mon_zero hu,mon_zero hv,
      zero_smul,zero_smul,add_zero]
  have hm : realMon (u++v) + realMon (twist u ++ v) = (2:ℝ) • (realMon u * realMon v) := by
    funext x
    simp only [realMon,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mon_append,
      mon_twist,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hprod : reynolds (V:=V) (G:=D) ρ (realMon u * realMon v) = realMon u * realMon v := by
    apply reynolds_fixed
    intro g x
    rw [Pi.mul_apply,Pi.mul_apply,realMon_inv h₁,realMon_inv h₂]
  apply eq_neg_of_add_eq_zero_left
  rw [row,row,← map_add,hm,map_smul,A.presentationMap_project,LinearMap.comp_apply,hprod,he,
    smul_zero]

lemma imag_zero (l : W) : A.presentationMap.project (imagMon l) = 0 := by
  have he : imagMon l ∘ ρ (sr 0) = -imagMon l := by
    funext x; simp [imagMon,mon_ref]
  have h := A.presentationMap_precomp (imagMon l) (sr 0)
  rw [he,map_neg] at h
  ext y
  exact neg_eq_self.mp (congrArg (fun q : Row ι => q y) h)

lemma weighted_row (l : W) (c : ℂ) :
    A.presentationMap.project (fun x => (c * monomial l x).re) = c.re • row A l := by
  have he : (fun x => (c * monomial l x).re) = c.re • realMon l - c.im • imagMon l := by
    funext x; rfl
  rw [he,map_sub,map_smul,map_smul,imag_zero,smul_zero,sub_zero,row]

end Polygon.Hexagon.Graded

