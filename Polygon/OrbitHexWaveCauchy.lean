import Polygon.OrbitHexWaveLoss

/-! Local Cauchy estimates on individual Fourier modes of the compact
resolvent. The factors h^m from the line scaling and h^(-m) from
integration by parts cancel for every order m. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Metric

def width (k : ℤ) : ℝ := if k = 0 then 1 else |(k:ℝ)|

lemma width_pos (k : ℤ) : 0 < width k := by
  unfold width
  split
  · exact one_pos
  · rename_i hk
    exact abs_pos.mpr (by exact_mod_cast hk)

def summand (k : ℤ) : ℝ := 1 / width k ^ 2

lemma summand_sum : Summable summand := by
  have h : Summable (fun i : ℤ => 1/(i:ℝ)^2) := Real.summable_one_div_int_pow.mpr (by decide)
  have hz : Summable (fun i : ℤ => if i = 0 then (1:ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s:={0})
    simp
  convert h.add hz using 1
  funext i
  by_cases hi : i = 0 <;> simp [summand,width,hi]

def window : Set ℝ := Set.Ioo (-1) 2

lemma on_window (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : t ∈ window :=
  ⟨lt_of_lt_of_le (by norm_num) ht.1,lt_of_le_of_lt ht.2 (by norm_num)⟩

lemma analyticIterate {F : ℂ → ℂ} {t : ℂ} (ha : AnalyticAt ℂ F t) (m : ℕ) :
    AnalyticAt ℂ (iteratedDeriv m F) t := by
  induction m with
  | zero => simpa using ha
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma restrict_iterate {F : ℂ → ℂ} {f : ℝ → ℂ} {t : ℝ}
    (ha : AnalyticAt ℂ F t) (h : ∀ᶠ u in 𝓝 t, f u = F u) (m : ℕ) :
    iteratedDeriv m f t = iteratedDeriv m F t ∧
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f t) t := by
  induction m generalizing t with
  | zero =>
    have hd : HasDerivAt f (deriv F t) t :=
      ha.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq h
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      And.intro h.self_of_nhds hd.differentiableAt.hasDerivAt
  | succ m ih =>
    have hs : ∀ᶠ u in 𝓝 t, iteratedDeriv m f u = iteratedDeriv m F u := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually ha.eventually_analyticAt,
        eventually_eventually_nhds.mpr h] with u hu hv
      exact (ih hu hv).1
    have hh := analyticIterate ha m
    have hz : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) F t) t := by
      rw [iteratedDeriv_succ]
      exact hh.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq hs
    have he : ∀ᶠ u in 𝓝 t, iteratedDeriv (m+1) f u = iteratedDeriv (m+1) F u := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hh.eventually_analyticAt,
        eventually_eventually_nhds.mpr hs] with u hu hv
      rw [iteratedDeriv_succ,iteratedDeriv_succ]
      exact (hu.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq hv).deriv
    refine ⟨by rw [iteratedDeriv_succ];exact hz.deriv,?_⟩
    rw [iteratedDeriv_succ (n:=m+1)]
    exact (((analyticIterate ha (m+1)).differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq he).differentiableAt).hasDerivAt

structure Disc (r B : ℝ) (f : ℝ → ℂ) (t : ℝ) where
  ext : ℂ → ℂ
  regular : DiffContOnCl ℂ ext (ball (t:ℂ) r)
  norm : ∀ z ∈ sphere (t:ℂ) r, ‖ext z‖ ≤ B
  real : ∀ᶠ u in 𝓝 t, f u = ext u

namespace Disc
variable {r B : ℝ} {f : ℝ → ℂ} {t : ℝ}

lemma control (D : Disc r B f t) (hr : 0 < r) (a : ℂ) (m : ℕ) :
    ‖iteratedDeriv m (fun s => a * f s) t‖ ≤ m.factorial * (‖a‖ * B) / r^m ∧
    HasDerivAt (iteratedDeriv m (fun s => a * f s))
      (iteratedDeriv (m+1) (fun s => a * f s) t) t := by
  have hF : DiffContOnCl ℂ (fun z => a * D.ext z) (ball (t:ℂ) r) :=
    ⟨(differentiableOn_const _).mul D.regular.differentiableOn,
      continuousOn_const.mul D.regular.continuousOn⟩
  have hd := restrict_iterate (hF.differentiableOn.analyticAt (ball_mem_nhds _ hr))
    (f:=fun s => a * f s) (D.real.mono fun _ he => congrArg (a * ·) he) m
  refine ⟨?_,hd.2⟩
  rw [hd.1]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr hF fun z hz => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (D.norm z hz) (norm_nonneg _)

end Disc

structure Resolution (h c B : ℝ) (A : ℕ → ℝ) (T : ℝ → ℂ) where
  mode : ℤ → ℝ → ℂ
  coeff : ℤ → ℂ
  uniform : ∀ k, ∀ t ∈ window, Nonempty (Disc (c / (h*width k)) (B/h^4) (mode k) t)
  decay : ∀ (m : ℕ) k, ‖coeff k‖ ≤ A m / (h*width k)^(m+2)
  evaluation : ∀ t ∈ window, T t = ∑' k, coeff k * mode k t

namespace Resolution

variable {h c B : ℝ} {A : ℕ → ℝ} {T : ℝ → ℂ} (D : Resolution h c B A T)

def term (k : ℤ) (s : ℝ) := D.coeff k * D.mode k s
def constant (c B : ℝ) (A : ℕ → ℝ) (m : ℕ) := (m.factorial:ℝ) * A m * B / c^m

theorem term_bound (hh : 0 < h) (hc : 0 < c) (hB : 0 ≤ B) (m : ℕ) (k : ℤ)
    (t : ℝ) (ht : t ∈ window) :
    ‖iteratedDeriv m (D.term k) t‖ ≤ constant c B A m / h^6 * summand k ∧
    HasDerivAt (iteratedDeriv m (D.term k)) (iteratedDeriv (m+1) (D.term k) t) t := by
  have hw := width_pos k
  have hb := (D.uniform k t ht).some.control (by positivity) (D.coeff k) m
  refine ⟨hb.1.trans ?_,hb.2⟩
  calc
    _ ≤ (m.factorial:ℝ) * (A m / (h*width k)^(m+2) * (B/h^4)) / (c/(h*width k))^m := by
      gcongr
      exact D.decay m k
    _ = _ := by
      rw [constant,summand,pow_add,div_pow]
      field_simp

end Resolution
end Polygon.Hexagon.Packet
