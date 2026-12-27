import Polygon.OrbitBandNested

/-! # Iteration with arbitrary integer angular offsets -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real Filter Topology Set OrbitMark OrbitMark.Closing OrbitMark.Closing.CyclicArms
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {a c : Fin m} {p : Fin m → ℝ} {u : ℝ} {w : Fin k → ℝ}
    {T : Finset (Fin m)} {E : Finset (Fin m × Fin m)}

lemma next_generic (hu : Mirror.Generic u) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Mirror.Generic (u+1+s) := by
  have he : 8*(u+1+0) ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨i,hi⟩
    apply hu (i-8)
    push_cast
    linarith
  have hg : ContinuousAt (fun t : ℝ => 8*(u+1+t)) 0 := by fun_prop
  have h := hg.preimage_mem_nhds (Real.isClosed_range_intCast.isOpen_compl.mem_nhds he)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h] with s hs i hi
  exact hs ⟨i,hi.symm⟩

def Locked (n : ℕ) (T : Finset (Fin m)) (offset : Fin m → ℕ) (u : ℝ) (p : Fin m → ℝ) :=
  ∀ j ∈ T, Lift n (units n (p j)) (u + offset j)

def deeper (T : Finset (Fin m)) (offset : Fin m → ℕ) (j : Fin m) :=
  if j ∈ T then offset j + 1 else 0

def Compressed (hn : 3 ≤ n) (hR : Regular n R) (F : Fin m → Label n A)
    (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ) (E : Finset (Fin m × Fin m))
    (d : ℕ) (T : Finset (Fin m)) (offset : Fin m → ℕ) :=
  ∀ u, Mirror.Generic u → ∀ p, Locked n T offset u p → Outside F D E p →
    BandProof hn hR d (row F D w E d p)

variable {offset : Fin m → ℕ}

theorem Compressed.start (j : Fin m)
    (h : ∀ p, RegularAt F D p → BandProof hn hR d (expression D F d p)) :
    Compressed hn hR F D (fun _ => 1) ∅ d {j} (fun _ => 0) := by
  intro _ _ p _ hp
  unfold row masked
  simpa only [Finset.sdiff_empty,one_mul,expression] using h p hp.regular

theorem Locked.inner (H : Locked n (insert a (insert c T)) (deeper T offset) u p)
    (hc : c ∉ T) (t s : ℝ) :
    Locked n T offset (u+1+s) (sweep n p T c t s) := by
  intro j hj
  have hne : j ≠ c := by rintro rfl; contradiction
  have h := H j (by simp [hj])
  simp only [deeper,if_pos hj,Nat.cast_add,Nat.cast_one] at h
  simp only [sweep,slide,shift,if_neg hne,zero_mul,add_zero,if_pos hj,units_step]
  rw [show u+1+s+(offset j:ℝ) = u+((offset j:ℝ)+1)+s by ring]
  exact h.add s

theorem Compressed.extend (H : Compressed hn hR F D w E d T offset)
    (P : Ports D w a c T) (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (ha : a ∉ T) (hc : c ∉ T) (hac : a ≠ c)
    (za : (F a).chord = false) (zc : (F c).chord = false)
    (zb : ∀ i ∈ T, (F i).chord = false)
    (he : Disjoint E (bridge a c T))
    (ho : ∀ i, w i ≠ 0 → offset (P.l i) = 0 ∧ offset (P.r' i) = 0) :
    Compressed hn hR F D (P.junction.retained w) (E ∪ bridge a c T) d
      (insert a (insert c T)) (deeper T offset) := by
  intro u hu p hh hp
  have h₁ : Lift n (units n (p a)) u := by simpa [deeper,ha] using hh a (by simp)
  have h₃ : Lift n (units n (p c)) u := by simpa [deeper,hc] using hh c (by simp)
  refine P.wrap h₅ hr ha hc hac za zc zb he hu h₁ h₃ ?_ hp ?_
  · intro i hi
    have h (j) (hj : j ∈ T) (hz : offset j = 0) : Lift n (units n (p j)) (u+1) := by
      simpa [deeper,hj,hz] using hh j (by simp [hj])
    exact ⟨h _ (P.left i hi).1 (ho i hi).1,h _ (P.right i hi).1 (ho i hi).2⟩
  · apply Eventually.of_forall
    intro t
    filter_upwards [next_generic hu] with s hs
    exact H _ hs _ (hh.inner hc t s)

end Polygon.Transfer.Shear.Order
