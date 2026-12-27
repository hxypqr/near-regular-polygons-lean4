import Polygon.OrbitSpatialTrace

/-! # Time subdivision followed by localization in an arbitrary open cover

First choose the number of time intervals. The cover of full cyclic
tuples can depend on that number. The spatial resolution and band
aperture can both be made arbitrarily small after this choice. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

variable {L : ℝ} {hn : 3 ≤ N} {hR : Regular N R}

structure Subdivision (hn : 3 ≤ N) (hR : Regular N R) (L : ℝ) where
  n : ℕ
  steps : 4 ≤ n
  radius : ℝ
  t : ℝ
  pos : 0 < t
  short : t < radius
  duration : (n:ℝ)*t+t = L
  fine : ∀ ε : ℝ, 0 < ε → ε ≤ radius → ∃ A, Fine hn hR A radius ε

theorem subdivisions (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t < δ := by
  obtain ⟨ρ,hρ,hf⟩ := fine_layouts h₅ hn hR
  have hd := lt_min hρ hδ
  obtain ⟨n,hn'⟩ := exists_nat_gt (max (L / min ρ δ) 4)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn'
  have ht : L / ((n:ℝ)+1) < min ρ δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at h₁
    nlinarith
  refine ⟨⟨n,by exact_mod_cast h₂.le,ρ,L/(n+1),by positivity,(lt_min_iff.mp ht).1,
    ?_,hf⟩,(lt_min_iff.mp ht).2⟩
  field_simp

structure Mesh (P : Subdivision hn hR L) where
  A : Layout N
  ε : ℝ
  positive : 0 < ε
  fine : Fine hn hR A P.radius ε
  W : Slab
  supported : W.Supported
  confined : Confined A P.radius P.t W

theorem Subdivision.refine_cover (P : Subdivision hn hR L) {ι : Type}
    (U : ι → Set (Fin (P.n+1) → Plane)) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, (∀ i, x i ∈ (body hn hR 0).pts) → Walk advance P.t x → ∃ j, x ∈ U j)
    {η : ℝ} (hη : 0 < η) :
    ∃ Y : Mesh P, Y.ε < η ∧ P.t-η < Y.W.lo ∧ Y.W.hi < P.t+η ∧
      ∀ w ∈ paths Y.A.m P.t P.n, ∃ j, ∀ x : Fin (P.n+1) → Plane,
        (∀ i, x i ∈ tsupport (Y.A.m (w i)).f) → x ∈ U j := by
  classical
  have hh := cover_walks hn hR P.radius U ho hc
  have hu := (eventually_lt_nhds (lt_min hη (P.pos.trans P.short))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨ε,hε,hl,h⟩ :=
    ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and (hu.and hh)).exists
  obtain ⟨A,H⟩ := P.fine ε hε (lt_min_iff.mp hl).2.le
  obtain ⟨V,hs,h₁,h₂,h₃⟩ := narrow H.smooth P.pos P.short hη
  refine ⟨⟨A,ε,hε,H,V,hs,h₃⟩,(lt_min_iff.mp hl).1,h₁,h₂,?_⟩
  change ∀ w ∈ paths A.m P.t P.n, _
  intro w hw
  apply h A H w
  have hW := (Finset.mem_filter.mp hw).2
  rw [abs_of_pos P.pos] at hW
  exact hW

end Polygon.Transfer.NormalForm.Sectors
