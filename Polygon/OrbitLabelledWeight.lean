import Polygon.OrbitLabelledCircuit

/-! # Cancelling the common denominator without identifying duplicate paths -/
noncomputable section
namespace Polygon.Transfer
open Real Finset OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms Wave
open scoped Classical

variable {n r k : ℕ} [NeZero n] [NeZero r] {ι : Type} [Fintype ι]
    {L : LabelData ι} {C : Circuit n r}

namespace LabelData.Arrangement
variable (A : L.Arrangement C)

theorem actual_product :
    (∏ j, diffraction n (alpha C.legs j) (betaRay C.legs j)) =
    (∏ i, if L.side i then (-1:ℝ) else 1) *
      ∏ j : Fin r, diffraction n (2*π/n*A.y (A.lab j)) (2*π/n*A.x (A.lab (j+1))) := by
  let σ := Equiv.addRight (1 : Fin r)
  rw [← Equiv.prod_comp σ (fun j => diffraction n (alpha C.legs j) (betaRay C.legs j)),
    ← Equiv.prod_comp A.lab (fun i => if L.side i then (-1:ℝ) else 1)]
  change (∏ j, diffraction n (alpha C.legs (j+1)) (betaRay C.legs (j+1))) = _
  simp_rw [A.incoming,A.outgoing]
  exact signed_arms σ (fun j => L.side (A.lab j)) (fun j => A.neg (A.lab j))
    (fun j => 2*π/n*A.y (A.lab j)) (fun j => 2*π/n*A.x (A.lab j))

theorem physical_weight :
    C.W = L.constant * ∏ e, A.factor e := by
  have hh : C.hits = ∑ i, L.hits i := by
    unfold Circuit.hits
    simp_rw [A.hits]
    exact Equiv.sum_comp A.lab L.hits
  have hs : ∏ i, √((C.legs i).length 0) = ∏ i, √(L.length i) := by
    simp_rw [A.length]
    exact Equiv.prod_comp A.lab (fun i => √(L.length i))
  have hp : (∏ _i : ι, (-1:ℝ)) * (∏ _i : ι, (-1:ℝ)) = 1 := by
    rw [← prod_mul_distrib]
    simp
  rw [Circuit.W,prod_div_distrib,hh,hs,A.actual_product,A.prod_factor,LabelData.constant]
  generalize (∏ _i : ι, (-1:ℝ)) = b at hp ⊢
  rw [div_mul_eq_mul_div,← mul_assoc,mul_assoc _ b b,hp,mul_one]
  ring

end LabelData.Arrangement

variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

theorem BandProof.labelled {B : CircuitFamily n r k} {b : Cutoff}
    (hb : Hexagon.Packet.Away b) (hs : B.Approximation b hn hR)
    (A : ∀ i, L.Arrangement (B.circuits i)) (d : ℕ) :
    BandProof hn hR d (moment (fun i => ∏ e, (A i).factor e) B.first d) := by
  apply BandProof.cancel L.constant_ne
  have he : L.constant • moment (fun i => ∏ e, (A i).factor e) B.first d =
      moment B.W B.first d := by
    funext x
    change L.constant * ∑ i, (∏ e, (A i).factor e) * (B.first i x)^d =
      ∑ i, (B.circuits i).W * (B.first i x)^d
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(A i).physical_weight,mul_assoc]
  rw [he]
  exact .cycle B b hb hs

end Polygon.Transfer
