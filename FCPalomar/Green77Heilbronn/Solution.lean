/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Wentao Li.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import FCPalomar.Green77Heilbronn.OAI.Geometry.HeilbronnTriangle.Main

/-!
# Ben Green's Open Problem 77: no almost $n^{-2}$ Heilbronn bound

This file proves `Green77.green_77`: there is no $o : \mathbb{N} \to \mathbb{R}$ with
$o(n) \to 0$ and $\alpha(n) \ll n^{-2+o(n)}$, where $\alpha(n)$ is the largest minimum triangle
area of $n$ non-collinear points in the closed unit disc (`Erdos507.α`).

The mathematics is OpenAI's (*A power improvement in the Heilbronn triangle lower bound*, OpenAI
Math Release preprint, September 2026, Theorem 1.1). Its Lean proof is OpenAI's library
openai/math, vendored under `FCPalomar/Green77Heilbronn/OAI/` with its import closure and ported
to the module system. That library proves `OAI.Problem355.heilbronn_power_lower_bound`: for
$\eta = $ `heilbronnExponent` $> 0$ there are sizes $n_j \to \infty$ and sets $P_j$ of $n_j \ge 3$
points in $[0,1]^2$ whose triangles all have area at least $n_j^{-2+\eta}$.

This file adds the bridge (namespace `Green77.Bridge`). The translation by $(-1/2, -1/2)$ maps
$P_j$ into the closed unit disc of `ℝ²` (`toE`), and $|$`triangle_area`$|$ of the images is
OpenAI's `triangleArea` (`abs_triangle_area_toE`). The image set is not collinear, since its
triangles have positive area, so $\alpha(n_j) \ge n_j^{-2+\eta}$ (`le_α`). If
$\alpha(n) \le C n^{-2+o(n)}$ eventually with $o(n) \to 0$, then $o(n_j) < \eta/2$ for large $j$,
and $n_j^{\eta/2} \le C$, which fails as $n_j \to \infty$.
-/

@[expose] public section

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry Finset

/-- Oriented angles make sense in 2d.

Note: this can't blindly be added to mathlib as it creates an "instance diamond"
with an instance for modules satisfying `is_empty`. -/
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- Two dimensional euclidean space is two-dimensional. -/
instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace EuclideanGeometry

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

noncomputable def triangle_area (a b c : P) : ℝ :=
  positiveOrientation.areaForm (a -ᵥ c) (b -ᵥ c) / 2

end EuclideanGeometry

open Asymptotics Filter Topology
open scoped EuclideanGeometry

namespace Erdos507

/--
The minimum (unsigned) area of a triangle determined by three distinct points in a set `S`.
Collinear triples count with area `0`. `EuclideanGeometry.triangle_area` is a signed area, so the
absolute value is taken before the infimum.
-/
noncomputable def minTriangleArea (S : Finset ℝ²) : ℝ :=
  sInf {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
    (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)}

/--
$\alpha(n)$ is the supremum of `minTriangleArea S` over all sets `S` of $n$ points in the unit disk.
-/
noncomputable def α (n : ℕ) : ℝ :=
  sSup (minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) })

end Erdos507

open Erdos507 Filter Topology

namespace Green77.Bridge

open OAI.Problem355

/-- The coordinates of `ℝ²` give `triangle_area` by the usual determinant formula. -/
lemma triangle_area_eq (a b c : ℝ²) :
    EuclideanGeometry.triangle_area a b c =
      ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 := by
  rw [EuclideanGeometry.triangle_area, Orientation.areaForm_to_volumeForm,
    positiveOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply]
  simp [Matrix.det_fin_two, Module.Basis.toMatrix]

/-- Translate a point of the unit square by $(-1/2, -1/2)$ into `ℝ²`. -/
noncomputable def toE (p : Point) : ℝ² := !₂[p.1 - 1 / 2, p.2 - 1 / 2]

@[simp] lemma toE_apply_zero (p : Point) : toE p 0 = p.1 - 1 / 2 := by simp [toE]

@[simp] lemma toE_apply_one (p : Point) : toE p 1 = p.2 - 1 / 2 := by simp [toE]

lemma toE_injective : Function.Injective toE := by
  intro p q h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [toE_apply_zero, toE_apply_one, sub_left_inj] at h0 h1
  exact Prod.ext h0 h1

/-- `toE` as an embedding. -/
noncomputable def toEEmb : Point ↪ ℝ² := ⟨toE, toE_injective⟩

lemma abs_triangle_area_toE (p q r : Point) :
    |EuclideanGeometry.triangle_area (toE p) (toE q) (toE r)| = triangleArea p q r := by
  rw [triangle_area_eq, triangleArea, abs_div, abs_two]
  congr 2
  simp only [toE_apply_zero, toE_apply_one]
  ring

lemma toE_mem_closedBall {p : Point} (hp : pointInUnitSquare p) :
    toE p ∈ Metric.closedBall (0 : ℝ²) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_one.2
  simp only [toE_apply_zero, toE_apply_one, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Three distinct points of a finite set give an injective `Fin 3` family. -/
lemma exists_injective_of_two_lt_card {S : Finset ℝ²} (hS : 2 < S.card) :
    ∃ p : Fin 3 → ℝ², Function.Injective p ∧ ∀ i, p i ∈ S := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hS
  refine ⟨![a, b, c], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simpa

/-- A collinear set has only triangles of area zero. -/
lemma triangle_area_eq_zero_of_collinear {S : Set ℝ²} (hS : Collinear ℝ S) {a b c : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : EuclideanGeometry.triangle_area a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hc).1 hS
  obtain ⟨r, rfl⟩ := hv a ha
  obtain ⟨s, rfl⟩ := hv b hb
  simp [EuclideanGeometry.triangle_area]

/-- Every triangle of a set of points in the closed unit disc has area at most `2`. -/
lemma minTriangleArea_le_two {S : Finset ℝ²} (hS : ↑S ⊆ Metric.closedBall (0 : ℝ²) 1) :
    minTriangleArea S ≤ 2 := by
  rw [minTriangleArea]
  set A := {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
      (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)} with hA
  by_cases hne : A.Nonempty
  · obtain ⟨x, p, hpinj, hp, rfl⟩ := hne
    have hbdd : BddBelow A := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, _, _, rfl⟩
      exact abs_nonneg _
    have hmem : |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| ∈ A := ⟨p, hpinj, hp, rfl⟩
    refine (csInf_le hbdd hmem).trans ?_
    have hn : ∀ i, ‖p i‖ ≤ 1 := fun i ↦ mem_closedBall_zero_iff.1 (hS (hp i))
    have h02 : ‖p 0 -ᵥ p 2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hn 0, hn 2])
    have h12 : ‖p 1 -ᵥ p 2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hn 1, hn 2])
    rw [EuclideanGeometry.triangle_area, abs_div, abs_two]
    have := positiveOrientation.abs_areaForm_le (p 0 -ᵥ p 2) (p 1 -ᵥ p 2)
    nlinarith [norm_nonneg (p 0 -ᵥ p 2), norm_nonneg (p 1 -ᵥ p 2)]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]
    norm_num

lemma bddAbove_α (n : ℕ) : BddAbove (minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) }) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨S, ⟨_, hS, _⟩, rfl⟩
  exact minTriangleArea_le_two hS

/-- The bridge: $n \ge 3$ points in the unit square whose triangles have area at least
$m > 0$ give $\alpha(n) \ge m$. -/
theorem le_α {P : Finset Point} {m : ℝ} (hm : 0 < m) (hcard : 3 ≤ P.card)
    (hP : pointsInUnitSquare P) (harea : triangleAreasAtLeast P m) : m ≤ α P.card := by
  set S := P.map toEEmb with hSdef
  have hmemS : ∀ x ∈ S, ∃ p ∈ P, toE p = x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨p, hp, rfl⟩
  -- every triangle of `S` has area at least `m`
  have hlow : ∀ p : Fin 3 → ℝ², Function.Injective p → (∀ i, p i ∈ S) →
      m ≤ |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| := by
    intro p hinj hp
    choose x hx hxe using fun i ↦ hmemS (p i) (hp i)
    have hne : ∀ i j, i ≠ j → x i ≠ x j := by
      intro i j hij h
      exact hij (hinj (by rw [← hxe i, ← hxe j, h]))
    rw [← hxe 0, ← hxe 1, ← hxe 2, abs_triangle_area_toE]
    exact harea _ (hx 0) _ (hx 1) _ (hx 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide))
  have hScard : S.card = P.card := Finset.card_map _
  obtain ⟨p, hpinj, hpS⟩ := exists_injective_of_two_lt_card (S := S) (by omega)
  have hball : ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hmemS x hx
    exact toE_mem_closedBall (hP q hq)
  have hncol : ¬ Collinear ℝ (S : Set ℝ²) := by
    intro hcol
    have h0 := triangle_area_eq_zero_of_collinear hcol (hpS 0) (hpS 1) (hpS 2)
    have := hlow p hpinj hpS
    rw [h0, abs_zero] at this
    linarith
  have hmin : m ≤ minTriangleArea S :=
    le_csInf ⟨_, p, hpinj, hpS, rfl⟩ (by rintro _ ⟨q, hq, hqS, rfl⟩; exact hlow q hq hqS)
  rw [← hScard]
  exact hmin.trans (le_csSup (bddAbove_α _) ⟨S, ⟨rfl, hball, hncol⟩, rfl⟩)

end Green77.Bridge


namespace Green77

/--
Given $n$ points in the unit disc, must there be a triangle of area at most $n^{-2+o(1)}$
determined by them?

No. OpenAI [OAI26] gives a Lean proof that there are $\eta > 0$ and an unbounded sequence of
sizes $n$ for which some $n$ points in the unit square determine only triangles of area at least
$n^{-2+\eta}$. A translate of the unit square lies in the unit disc, so
$\alpha(n) \ge n^{-2+\eta}$ for these $n$. [OAI26, Theorem 1.1] states the bound for all large
$n$ (`Erdos507.erdos_507.variants.lower_power`).
-/
theorem green_77 :
    ¬ ∃ (o : ℕ → ℝ), Tendsto o atTop (𝓝 0) ∧
      α ≪ fun n ↦ n ^ (-2 + o n) := by
  rintro ⟨o, ho, hO⟩
  obtain ⟨hη, n, P, hn, hP⟩ := OAI.Problem355.heilbronn_power_lower_bound
  set η := OAI.Problem355.heilbronnExponent
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨c, hc0, hc⟩ := hO.exists_pos
  have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη2).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ m : ℕ in atTop, ‖α m‖ ≤ c * ‖(m : ℝ) ^ (-2 + o m)‖ ∧ o m < η / 2 ∧
      1 ≤ m ∧ c < (m : ℝ) ^ (η / 2) :=
    hc.bound.and ((ho.eventually (gt_mem_nhds hη2)).and
      ((eventually_ge_atTop 1).and (hpow.eventually_gt_atTop c)))
  obtain ⟨j, hb, hoj, h1, hcj⟩ := (hn.eventually hev).exists
  obtain ⟨h3, hcard, hsq, harea⟩ := hP j
  have hm : 0 < (n j : ℝ) ^ (-2 + η) := by positivity
  have hlow : (n j : ℝ) ^ (-2 + η) ≤ α (n j) := by
    rw [← hcard]
    exact Bridge.le_α (by rwa [hcard]) (by omega) hsq (by simpa [hcard] using harea)
  have hnpos : (1 : ℝ) ≤ n j := by exact_mod_cast h1
  have hpos : (0 : ℝ) < n j := by linarith
  have hup : α (n j) ≤ c * (n j : ℝ) ^ (-2 + η / 2) := by
    calc α (n j) ≤ ‖α (n j)‖ := Real.le_norm_self _
      _ ≤ c * ‖(n j : ℝ) ^ (-2 + o (n j))‖ := hb
      _ = c * (n j : ℝ) ^ (-2 + o (n j)) := by
          rw [Real.norm_of_nonneg (by positivity)]
      _ ≤ c * (n j : ℝ) ^ (-2 + η / 2) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hnpos (by linarith)) hc0.le
  have hsplit : (n j : ℝ) ^ (-2 + η) = (n j : ℝ) ^ (-2 + η / 2) * (n j : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add hpos]
    ring_nf
  have hq : 0 < (n j : ℝ) ^ (-2 + η / 2) := by positivity
  have : (n j : ℝ) ^ (η / 2) ≤ c := by
    have := hlow.trans hup
    rw [hsplit, mul_comm c] at this
    exact le_of_mul_le_mul_left this hq
  linarith

end Green77

end
