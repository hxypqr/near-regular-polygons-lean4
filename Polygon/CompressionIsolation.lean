import Polygon.CompressionClasses

/-! # From reduced patterns to single-arm isolation

The geometric and combinatorial input here is a cover of short reduced
chains. The cover groups them by a fixed squared length, a direction
with unrestricted scalar, or a one-parameter family of runs. It need
not indicate which chains collide with the target. The arithmetic
bounds in this file remove the exceptional twist exponents.
-/

noncomputable section
namespace Polygon
namespace Compression

open Unfolding Filter Finset

variable {n : ℕ} {P : Type*}

structure Catalog (n : ℕ) where
  fixed : Finset ℝ
  runs : Finset (Run n)
  dirs : Finset ℝ

def Catalog.size (G : Catalog n) := G.fixed.card + G.runs.card + G.dirs.card

def Target.height (U : Target n) := 1+|U.A.val|+|U.D.val|+|U.C.val|

/-- The index P describes a physical piece, len its length. The last
implication is the geometric identification of aligned words up to the
allowed symmetries. It only applies to normalized vertical axes. -/
def Catalog.Covers (G : Catalog n) (U : Target n) (len : P → ℝ)
    (period : P → Prop) (copy : ℕ → P → Prop) (B m : ℕ) : Prop :=
  ∀ p, ¬period p → ∃ w : Chain n, w.square.val = len p ^ 2 ∧
    (w.blocks.length ≤ B → (len p)^2 ≤ U.height * ((2:ℝ)^m)^2 →
    len p ^ 2 ∈ G.fixed ∨ (direction w.blocks).val ∈ G.dirs ∨
      ∃ r ∈ G.runs, ∃ t : ℚ, len p ^ 2 = r.P U t ∧
        ∀ k : ℕ, r.Aligned U k t → copy k p)

/-- Power saving for the catalogs at a cofinal sequence of cutoffs.
At X = 2^((d+1)m), the catalog has size at most 2^(dm). -/
def Sparse (U : Target n) (len : P → ℝ) (period : P → Prop)
    (copy : ℕ → P → Prop) : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, ∃ᶠ m : ℕ in atTop, ∃ G : Catalog n,
    G.size ≤ 2^(d*m) ∧ G.Covers U len period copy B ((d+1)*m)

private theorem small_sets {ι : Type*} (s : Finset ι) (f : ι → Finset ℕ)
    (M : ℕ) (h : ∀ i, (f i).card ≤ M) :
    (s.biUnion f).card ≤ s.card*M :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul s (fun i => (f i).card) M
    (fun i _ => h i)).trans_eq (by simp))

private theorem preimage_le (f : ℕ → ℝ) (hf : Function.Injective f) (s : Finset ℝ) :
    (s.preimage f hf.injOn).card ≤ s.card := by
  classical
  rw [Finset.card_preimage]
  exact Finset.card_filter_le _ _

/-- Explicit bound for the excluded exponents at one scale. -/
theorem Catalog.remove (hn : 5 ≤ n) (hne : n ≠ 6) (U : Target n)
    (G : Catalog n) {m N : ℕ} (hc : ∀ Q : ℝ, (U.hits m Q).card ≤ N)
    (S : Finset ℝ) :
    ∃ bad : Finset ℕ, bad.card ≤ G.fixed.card + G.runs.card*4 +
        (G.dirs.card+S.card)*N ∧
      ∀ k : ℕ, k ≤ 2^m → k ∉ bad →
        U.P k ∉ G.fixed ∧
        (∀ r ∈ G.runs, ∀ t : ℚ, U.P k = r.P U t → r.Aligned U k t) ∧
        (∀ Q ∈ G.dirs, ¬∃ b : ground n, U.P k = Q*b.val^2) ∧
        (∀ Q ∈ S, ¬∃ b : ground n, U.P k = Q*b.val^2) := by
  classical
  choose f hf hg using fun r : Run n => r.exceptions U hn hne
  let X := G.fixed.preimage (fun k : ℕ => U.P k) U.injective.injOn
  let Y := fun r => (f r).preimage (fun k : ℕ => (k:ℝ)) Nat.cast_injective.injOn
  let Z := fun q => U.hits m q
  refine ⟨(X ∪ G.runs.biUnion Y) ∪ (G.dirs ∪ S).biUnion Z,?_,?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (preimage_le _ U.injective G.fixed) (small_sets G.runs Y 4 fun r =>
          (preimage_le _ Nat.cast_injective (f r)).trans (hf r)))
    · exact (small_sets _ Z N hc).trans (Nat.mul_le_mul_right N (Finset.card_union_le _ _))
  · intro k hk ho
    simp only [X,Y,Z,Finset.mem_union,not_or,Finset.mem_preimage] at ho
    have h (Q) (hQ : Q ∈ G.dirs ∪ S) (he : ∃ b : ground n, U.P k = Q*b.val^2) : False :=
      ho.2 (Finset.mem_biUnion.mpr ⟨Q,hQ,U.mem_hits.mpr ⟨hk,he⟩⟩)
    refine ⟨ho.1.1,?_,fun Q hQ => h Q (mem_union_left _ hQ),
      fun Q hQ => h Q (mem_union_right _ hQ)⟩
    intro r hr
    exact hg r k (fun h' => ho.1.2 (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_preimage.mpr h'⟩))

theorem power_room (d C : ℕ) :
    ∀ᶠ m : ℕ in atTop, C*m^d ≤ 2^m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)).const_mul
    (C:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with m hm
  change (C:ℝ)*((m:ℝ)^d/2^m) < 1 at hm
  rw [← mul_div_assoc,div_lt_one (by positivity)] at hm
  exact_mod_cast hm.le

private theorem capacity (d s e H L N : ℕ) (hH : 0 < H) :
    ∀ᶠ m : ℕ in atTop, ∀ G : Catalog n, G.size ≤ 2^(d*m) →
      ∀ z : ℕ, z ≤ G.fixed.card + G.runs.card*4 +
       (G.dirs.card+s)*((2*((d+1)*m)+1)*H)^e →
        L*(N+z+1) ≤ 2^((d+1)*m) := by
  let C := ((2*(d+1)+1)*H)^e
  filter_upwards [power_room e (L*(N+7+s)*C),eventually_ge_atTop 1] with m h hm
  intro G hg z hz
  let X := 2^(d*m)
  let Y := C*m^e
  have hy : 1 ≤ Y := by
    show 0 < Y
    unfold Y C
    positivity
  have hx : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hp : ((2*((d+1)*m)+1)*H)^e ≤ Y := by
    unfold Y C
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hd : G.dirs.card ≤ X := by unfold Catalog.size at hg; exact le_trans (by omega) hg
  have hfix : G.fixed.card + G.runs.card*4 ≤ 5*X := by
    unfold Catalog.size at hg
    unfold X
    omega
  have hub : z ≤ 5*X + (X+s)*Y := hz.trans
    (Nat.add_le_add hfix (Nat.mul_le_mul (Nat.add_le_add_right hd s) hp))
  have hr : N+z+1 ≤ X*((N+7+s)*Y) := by
    have hxy : 1 ≤ X*Y := Nat.mul_le_mul hx hy
    nlinarith only [hub,hxy,Nat.mul_le_mul_left N hxy,Nat.mul_le_mul_left X hy,
      Nat.mul_le_mul_right (s*Y) hx]
  calc
    _ ≤ L*(X*((N+7+s)*Y)) := Nat.mul_le_mul_left _ hr
    _ = X*(L*(N+7+s)*C*m^e) := by unfold Y; ring
    _ ≤ X*2^m := Nat.mul_le_mul_left X h
    _ = _ := by unfold X; rw [← pow_add,add_mul,one_mul]

private theorem available {m N L : ℕ} (hL : 0 < L) (bad : Finset ℕ)
    (h : L*(N+bad.card+1) ≤ 2^m) :
    ∃ k : ℕ, N < k ∧ k ≤ 2^m ∧ L ∣ k ∧ k ∉ bad := by
  let f := fun i => L*(N+i+1)
  have hf : Function.Injective f := by
    intro i j he
    have := Nat.eq_of_mul_eq_mul_left hL he
    omega
  have hc : bad.card < ((range (bad.card+1)).image f).card := by
    rw [card_image_of_injective _ hf,card_range];omega
  obtain ⟨k,hk,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  have hi' : i ≤ bad.card := by simpa using hi
  exact ⟨_,by nlinarith,
    (Nat.mul_le_mul_left L (show N+i+1 ≤ N+bad.card+1 by omega)).trans h,
    dvd_mul_right _ _,hout⟩

/-- For any cofinal arithmetic progression of multiples there are
arbitrarily large twists avoiding the prescribed classes and admitting
only aligned competitors. -/
theorem isolate (hn : 5 ≤ n) (hne : n ≠ 6) (U : Target n)
    (len : P → ℝ) (period : P → Prop) (copy : ℕ → P → Prop)
    (hcover : Sparse U len period copy) (S : Finset ℝ) (N L : ℕ) (hL : 0 < L) :
    ∃ k : ℕ, N < k ∧ L ∣ k ∧
      (∀ Q ∈ S, ¬∃ b : ground n, U.P k = Q*b.val^2) ∧
      ∀ p, ¬period p → len p ^ 2 = U.P k → copy k p := by
  obtain ⟨B,hB⟩ := bounded_blocks hn hne U.leading U.D U.C
  obtain ⟨K,hK⟩ := eventually_atTop.mp hB
  obtain ⟨d,hd⟩ := hcover B
  obtain ⟨H,hH,hcnt⟩ := U.class_count
  obtain ⟨m,⟨G,hg,hc⟩,hcap⟩ := (hd.and_eventually
    (capacity (n := n) d S.card (Module.finrank ℚ (ground n)*2) H L (N+K) hH)).exists
  let M := (d+1)*m
  obtain ⟨bad,hcard,hout⟩ := Catalog.remove hn hne U G (hcnt M) S
  obtain ⟨k,hk,hkm,hdiv,hgood⟩ := available hL bad (hcap G hg _ hcard)
  obtain ⟨hfix,hr,hd',hs⟩ := hout k hkm hgood
  refine ⟨k,by omega,hdiv,hs,?_⟩
  intro p hp he
  obtain ⟨w,hw,hwc⟩ := hc p hp
  have hw' : w.square = U.F k := Subtype.ext ((hw.trans he).trans (U.value k).symm)
  have hb := hK k (by omega) w hw'
  have hh : len p ^ 2 ≤ U.height * ((2:ℝ)^M)^2 := by
    rw [he,← U.value]
    have ht : (k:ℝ) ≤ 2^M := by exact_mod_cast hkm
    refine le_trans (quadratic_upper U.A U.D U.C
      (by exact_mod_cast (show 1 ≤ k by omega))) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
      (by positivity)
  rcases hwc hb hh with h|h|⟨r,hR,t,hT,hcopy⟩
  · exact False.elim (hfix (he ▸ h))
  · apply False.elim
    apply hd' _ h
    refine ⟨w.scalar,?_⟩
    rw [← he,← hw,Chain.square,Subfield.coe_mul,
      show (w.scalar^2).val = w.scalar.val^2 from map_pow (ground n).subtype w.scalar 2,mul_comm]
  · exact hcopy k (hr r hR t (he.symm.trans hT))

/-- Select all labels successively and certify every competing cycle
with at most that many pieces. The hypotheses no longer ask for
isolation or pairwise distinct square classes. Selection can impose an
arbitrary lower bound on every twist, and all are multiples of 2n. -/
theorem admissible {ι : Type*} [Fintype ι] (hn : 5 ≤ n) (hne : n ≠ 6)
    (hr : 3 ≤ Fintype.card ι) (U : ι → Target n) (length : ι → ℕ → ℝ)
    (len : P → ℝ) (period : P → Prop) (copy : ι → ℕ → P → Prop)
    (hcover : ∀ i, Sparse (U i) len period (copy i)) (N : ι → ℕ)
    (hreal : ∀ i k, N i < k → 2*n ∣ k →
      Developed n (length i k) ∧ length i k ^ 2 = (U i).P k) :
    ∃ k : ι → ℕ, (∀ i, N i < k i ∧ 2*n ∣ k i) ∧
      (Pairwise fun i j => ¬ ∃ c : ground n,
        length i (k i) ^ 2 = length j (k j) ^ 2 * (c.val)^2) ∧
      ∀ {κ : Type} [Fintype κ] (p : κ → P) (geo : κ → κ → Bool → Prop),
        (∀ j, Developed n (len (p j))) →
        (∀ j, period (p j) → Fintype.card κ = 1) →
        (∀ j l sheet, geo j l sheet → Developed n (len (p j) + len (p l))) →
        (∑ i, length i (k i)) = (∑ j, len (p j)) → Fintype.card κ ≤ Fintype.card ι →
        Fintype.card κ = Fintype.card ι ∧ (∀ j, ¬period (p j)) ∧
        (∃! f : ι ≃ κ, ∀ i, len (p (f i)) = length i (k i) ∧ copy i (k i) (p (f i))) ∧
        (∀ j l, j ≠ l → ∀ sheet, ¬geo j l sheet) ∧
        (∀ σ : Equiv.Perm κ, (∀ j, len (p (σ j)) = len (p j)) → σ = 1) := by
  let good := fun i k => N i < k ∧ 2*n ∣ k ∧
    ∀ p, ¬period p → len p = length i k → copy i k p
  have h (i : ι) (S : Finset ℝ) : ∃ k, good i k ∧ Developed n (length i k) ∧
      ∀ a ∈ S, ¬ ∃ c : ground n, length i k ^ 2 = a*c.val^2 := by
    obtain ⟨k,hk,hdiv,havoid,hcopy⟩ :=
      isolate hn hne (U i) len period (copy i) (hcover i) S (N i) (2*n) (by omega)
    obtain ⟨hd,he⟩ := hreal i k hk hdiv
    exact ⟨k,⟨hk,hdiv,fun p hp heq => hcopy p hp ((congrArg (·^2) heq).trans he)⟩,hd,
      by rw [he]; exact havoid⟩
  obtain ⟨k,hk,hd⟩ := choose_labels length good h
  refine ⟨k,fun i => ⟨(hk i).1.1,(hk i).1.2.1⟩,hd,?_⟩
  intro κ _ p geo hp hper hgeo hs hcard
  exact Unfolding.admissible (by omega : 3 ≤ n) hr (fun i => length i (k i))
    (fun j => len (p j)) (fun i => (hk i).2) hp hd (fun j => period (p j)) hper
    (fun i j => copy i (k i) (p j)) (fun i j => (hk i).1.2.2 (p j)) geo hgeo hs hcard

end Compression
end Polygon
