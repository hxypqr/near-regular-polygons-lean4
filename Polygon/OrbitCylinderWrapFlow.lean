import Polygon.OrbitCylinderWrapPorts

/-! # Sewing folded strips with the actual reflection word -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
open scoped Classical
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F : Room}
    {s u v x y z : ℝ} {i : Fin n} {R : Plane → Plane → Prop}

theorem flow (hn : 5 ≤ n) (H : Arena (0 : space n) K) (hx : 0 < x)
    (C : Cell n) (t : List (Cell n)) (hc : (C :: t).IsChain Cell.follows)
    (hh : ∀ D ∈ C :: t, D.crosses x y) (hf : ((C :: t).getLast (by simp)).ends)
    (hs : switch s) (hF : Has n C.j a F) (hu : |u| ≤ half n C.j a)
    (hb : turns a m = b) (hv : Arrives C b v)
    (hi : t = [] → |u| < half n C.j a ∨ m ≠ 0)
    (hp : m ≠ 0 → s*u < half n C.j a ∧ -s*v < half n C.j (!b))
    (he : y/x*width n C.j = v-u+s*m*pitch n C.j) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) (F.locate 0 u) (F.speed x y)
      ((width n C.j + (t.map (fun B => width n B.j)).sum)/x) l := by
  induction t generalizing C s a F u m b v with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero]
    have hj := hi rfl
    have ht : C.ends := by simpa using hf
    exact (full hn H hs hx hF hu hb hv.bound (hj.imp_right Or.inr) hp he
      (fun G hG => terminal_port hn ht hv hG x y)).finish H
  | cons D t ih =>
    obtain ⟨hd,hc⟩ := List.isChain_cons_cons.mp hc
    have ho : ∀ B ∈ D :: t, B.crosses x y := fun B hB => hh _ (List.mem_cons_of_mem _ hB)
    have h₁ := full hn H hs hx hF hu hb hv.bound (.inr (.inl (hv.strict hd.strict.1))) hp he
      (fun G hG => next_port hn H hd hv hG x y)
    rw [List.map_cons,List.sum_cons,add_div]
    apply h₁.prepend H
    rintro q w ⟨G,hG,rfl,rfl⟩
    obtain ⟨r,c,z,k,hr,hz,hc',he',hk⟩ := route hn hx (ho D (List.mem_cons_self ..))
    have hy : |D.u| < half n D.j D.left := D.lower.lt_of_ne hd.strict.2
    exact ih D hc ho (by simpa using hf) hr hG hy.le hc' hz (fun _ => .inl hy)
      (fun h₀ => ⟨lt_of_le_of_lt ((le_abs_self _).trans_eq
        (by rw [abs_mul,hr.abs,one_mul])) hy,hk.resolve_left h₀⟩) he'

end Polygon.Transfer.Shear.Axis.Strips.Wrap
