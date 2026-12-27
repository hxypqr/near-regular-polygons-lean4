import Polygon.OrbitRouteMovingStable
import Polygon.OrbitSpatialSimultaneous

/-! # Frozen and moving meshes with the same chart data -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Metric Set OrbitMark OrbitFactor Tail.Fan
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L r : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}

structure Mobile (Y : Mesh P) (Z : Slab) where
  G : EvenFamily hn hR Y.A
  fine : ∀ᶠ z in 𝓝 (0:space n), Fine hn hR (G.layout z) P.radius Y.ε
  short : ∀ᶠ z in 𝓝 (0:space n), Confined (G.layout z) P.radius P.t Y.W
  double : ∀ᶠ z in 𝓝 (0:space n), Confined (G.layout z) P.radius (P.t+P.t) Z

namespace Mobile
open scoped Classical
variable (F : Mobile Y Z)

structure Ready (z : space n) : Prop where
  fine : Fine hn hR (F.G.layout z) P.radius Y.ε
  short : Confined (F.G.layout z) P.radius P.t Y.W
  double : Confined (F.G.layout z) P.radius (P.t+P.t) Z
  support : ∀ i, (F.G.layout z).supports i ⊆ Y.A.supports i
  valid : (F.G.layout z).Valid (body hn hR z) (displaced z) P.radius
  even : ∀ (j : Fin n) (x : Plane), dist x (reflectSide j z x) ≤ F.G.radius →
    ∀ i, (F.G.m z i).f (reflectSide j z x) = (F.G.m z i).f x
  constant : ∀ j, ∀ x ∈ closedBall (point j z) F.G.radius,
    ∀ i, (F.G.m z i).f x = (F.G.m z i).f (point j z)

theorem ready : ∀ᶠ z in 𝓝 (0:space n), F.Ready z := by
  filter_upwards [F.fine,F.short,F.double,F.G.supported,F.G.valid Y.fine.valid,
    F.G.even,F.G.constant] with z a b c d e f g using ⟨a,b,c,d,e,f,g⟩

def place (z : space n) (hz : F.Ready z) : Mesh P :=
  ⟨F.G.layout z,Y.ε,Y.positive,hz.fine,Y.W,Y.supported,hz.short⟩

private lemma links_mono {α : Type} {p q : α → α → Prop} (h : ∀ i j, p i j → q i j)
    (k : ℕ) (w : Fin (k+1) → α) (hw : links p p k w) : links q q k w := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => exact h _ _ hw
    | succ k =>
      rw [links] at hw ⊢
      exact ⟨h _ _ hw.1,ih (Fin.tail w) hw.2⟩

variable {z : space n} (hz : F.Ready z)
include hz

theorem separated {k : ℕ} {w : Fin (k+1) → Fin Y.A.count} {i : Fin (k+1)}
    {p : space n} {U : Bool → Set Rays} (h : Y.A.separated p w i U) :
    (F.place z hz).A.separated p w i U := by
  have he (A : Layout n) (w : Fin (k+1) → Fin A.count) :
      A.prior w i = A.supports (w (previous i)) := by
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [Layout.prior,previous,predecessor,Fin.cases_succ,Fin.cases_zero]
  intro x hx y hy
  rw [he] at hx
  exact h x (by rw [he]; exact hz.support _ hx) y (hz.support _ hy)

theorem retained : (F.place z hz).retained ⊆ Y.retained := by
  intro w hw
  obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hw
  have h (i j : Fin Y.A.count) :
      Reach (F.G.m z i) (F.G.m z j) |P.t| → Reach (Y.A.m i) (Y.A.m j) |P.t| := by
    rintro ⟨x,hx,y,hy,hd⟩
    exact ⟨x,hz.support i hx,y,hz.support j hy,hd⟩
  obtain ⟨hl,he⟩ := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,links_mono h _ w hl,h _ _ he⟩,?_⟩
  rintro ⟨i,U,hU,hu⟩
  exact hm ⟨i,U,hU,hu.mono fun _ h' => F.separated hz h'⟩

theorem clear (hc : Y.ClearMesh r) : (F.place z hz).ClearMesh r := by
  intro w hw x hx
  exact hc w (F.retained hz hw) x (fun i => hz.support _ (hx i))

theorem surviving (r : ℝ) (S : Window.Schedule (P.n+1)) :
    (F.place z hz).surviving r Z S ⊆ Y.surviving r Z S := by
  intro w hw
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hw).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i h => ha i (fun x hx => h x
    (hz.support _ hx)),?_⟩
  rintro ⟨i,U,hU,hu⟩
  exact hb ⟨i,U,hU,hu.mono fun _ h' => F.separated hz h'⟩

theorem cover {J : Window.Schedule (P.n+1) → Type}
    {U : ∀ S : Window.Schedule (P.n+1), (Fin (S.degree+1) → Fin n) → J S →
      Set (Fin (S.degree+1) → Plane)} (hc : localizedCover Y r Z J U) :
    localizedCover (F.place z hz) r Z J U := by
  intro S w hw
  obtain ⟨j,hj⟩ := hc S w (F.surviving hz r S hw)
  exact ⟨j,fun x hx => hj x (fun i => hz.support _ (hx i))⟩

end Mobile
end Polygon.Transfer.NormalForm.Sectors

