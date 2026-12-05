module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, "On Necessary and
   Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle",
   arXiv:2601.10669 (v1), https://arxiv.org/abs/2601.10669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2601_10669.ContractiveIteration

/-!
# Nonconvergent Orbit on a Half-Open Interval

Formalization of Example 4 of Vasil Zhelinski, *On Necessary and Sufficient Conditions for Fixed
Point Convergence: A Contractive Iteration Principle* (`arXiv:2601.10669v1`).

## Main declarations

- `nonconvergentInterval`, `nonconvergentMap`, `nonconvergentOrbitSeq`: the half-open interval
  $I = [1/2, 1)$, self-map
  $T(x) = x - 2 \frac{(x - 1)^2}{2x - 3} \sin\bigl(\frac{\pi}{1 - x}\bigr)$, and explicit orbit
  sequence $x_{n+1} = \frac{4(n+1) - 1}{4(n+1) + 1}$ starting at $x_1 = 3 / 5$.
- `mapsTo_nonconvergentMap`: invariance $T(I) \subseteq I$.
- `nonconvergentOrbitSeq_mem`, `nonconvergentMap_nonconvergentOrbitSeq`,
  `iterate_nonconvergentMap_three_fifths`, `tendsto_nonconvergentOrbitSeq`: proof that
  $T^{[n]}(3/5) = \frac{4(n+1) - 1}{4(n+1) + 1} \in I$ for every $n \in \mathbb{N}$ and that
  $\lim_{n \to \infty} T^{[n]}(3/5) = 1 \notin I$.
- `no_complete_invariant_subset_containing_three_fifths`,
  `no_closed_cover_universalIterativeContraction_nonconvergentInterval`: absence of any closed
  (equivalently complete in $\mathbb{R}$) $T$-invariant subset of $I$ containing $3/5$,
  ruling out the closed-cover hypothesis of Theorem 6 (`\label{t3}`,
  `exists_closed_cover_universalIterativeContraction_iff`).
- `not_tendsto_fixedPt_nonconvergentMap_three_fifths`,
  `exists_not_tendsto_fixedPt_nonconvergentMap`: proof that the orbit of $3 / 5$ does not
  converge in $I$ and existence of $x \in I$ whose orbit $\{T^{[n]} x\}_{n \ge 0}$ does not
  converge to any fixed point of $T$ in $I$ (deduced via Theorem 6).

## Source correspondence

- `arXiv:2601.10669v1`, `Zhelinski.tex`, Example 4
- Theorem 6: referenced via `exists_closed_cover_universalIterativeContraction_iff`
-/

@[expose] public section

namespace Papers.arxiv_2601_10669

open Filter Function Set
open scoped Topology

section Definitions

/-- The half-open interval $I = [1 / 2, 1)$. -/
noncomputable def nonconvergentInterval : Set ℝ :=
  Set.Ico (1 / 2 : ℝ) 1

lemma nonconvergentInterval_def :
    nonconvergentInterval = Set.Ico (1 / 2 : ℝ) 1 :=
  rfl

@[simp, grind =]
lemma mem_nonconvergentInterval_iff {x : ℝ} :
    x ∈ nonconvergentInterval ↔ (1 / 2 : ℝ) ≤ x ∧ x < 1 :=
  Iff.rfl

/-- The self-map $T(x) = x - 2 \frac{(x - 1)^2}{2x - 3} \sin\bigl(\frac{\pi}{1 - x}\bigr)$. -/
noncomputable def nonconvergentMap (x : ℝ) : ℝ :=
  x - 2 * ((x - 1) ^ 2 / (2 * x - 3)) * Real.sin (Real.pi / (1 - x))

lemma nonconvergentMap_def (x : ℝ) :
    nonconvergentMap x = x - 2 * ((x - 1) ^ 2 / (2 * x - 3)) * Real.sin (Real.pi / (1 - x)) :=
  rfl

/-- The explicit orbit sequence $x_{n+1} = \frac{4(n+1) - 1}{4(n+1) + 1}$ ($n \in \mathbb{N}$),
starting at $x_1 = 3 / 5$. -/
noncomputable def nonconvergentOrbitSeq (n : ℕ) : ℝ :=
  (4 * (n + 1 : ℝ) - 1) / (4 * (n + 1 : ℝ) + 1)

lemma nonconvergentOrbitSeq_def (n : ℕ) :
    nonconvergentOrbitSeq n = (4 * (n + 1 : ℝ) - 1) / (4 * (n + 1 : ℝ) + 1) :=
  rfl

@[simp]
lemma nonconvergentOrbitSeq_zero : nonconvergentOrbitSeq 0 = 3 / 5 := by
  norm_num [nonconvergentOrbitSeq]

end Definitions

section InvarianceAndOrbit

/-- $T(I) \subseteq I$. -/
theorem mapsTo_nonconvergentMap :
    Set.MapsTo nonconvergentMap nonconvergentInterval nonconvergentInterval := by
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  set u : ℝ := 1 - x
  have hu0 : 0 < u := by simp [u]; linarith
  have hu2 : u ≤ 1 / 2 := by simp [u]; linarith
  have hden : 2 * x - 3 = -(2 * u + 1) := by simp [u]; ring
  have hdenPos : 0 < 2 * u + 1 := by linarith
  set A : ℝ := 2 * u ^ 2 / (2 * u + 1)
  have hApos : 0 < A := by positivity
  have hcoeff : -(2 * ((x - 1) ^ 2 / (2 * x - 3))) = A := by
    have hnum : (x - 1) ^ 2 = u ^ 2 := by simp [u]; ring
    simp only [A]
    rw [hnum, hden]
    field_simp [hdenPos.ne']
  have hTeq : nonconvergentMap x = x + A * Real.sin (Real.pi / (1 - x)) := by
    simp only [nonconvergentMap]
    calc
      x - 2 * ((x - 1) ^ 2 / (2 * x - 3)) * Real.sin (Real.pi / (1 - x))
          = x + -(2 * ((x - 1) ^ 2 / (2 * x - 3))) * Real.sin (Real.pi / (1 - x)) := by ring
      _ = x + A * Real.sin (Real.pi / (1 - x)) := by rw [hcoeff]
  refine ⟨?_, ?_⟩
  · by_cases hxmid : x ≤ 2 / 3
    · have hu3 : 1 / 3 ≤ u := by simp [u]; linarith
      have harg_lo : 2 * Real.pi ≤ Real.pi / (1 - x) := by
        change 2 * Real.pi ≤ Real.pi / u
        rw [le_div_iff₀ hu0]
        nlinarith [Real.pi_pos, hu2]
      have harg_hi : Real.pi / (1 - x) ≤ 3 * Real.pi := by
        change Real.pi / u ≤ 3 * Real.pi
        rw [div_le_iff₀ hu0]
        nlinarith [Real.pi_pos, hu3]
      have hsin : 0 ≤ Real.sin (Real.pi / (1 - x)) := by
        have hshift : Real.sin (Real.pi / (1 - x) - 2 * Real.pi) =
            Real.sin (Real.pi / (1 - x)) :=
          Real.sin_sub_two_pi (Real.pi / (1 - x))
        rw [← hshift]
        exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      rw [hTeq]
      nlinarith
    · push Not at hxmid
      have hu3 : u < 1 / 3 := by simp [u]; linarith
      have hsin : -1 ≤ Real.sin (Real.pi / (1 - x)) := Real.neg_one_le_sin _
      have hlower : x - A ≤ nonconvergentMap x := by
        rw [hTeq]
        nlinarith
      have hrem : 0 < (1 - 8 * u ^ 2) / (2 * (2 * u + 1)) :=
        div_pos (by nlinarith) (by linarith)
      have hdiff : x - A = 1 / 2 + (1 - 8 * u ^ 2) / (2 * (2 * u + 1)) := by
        have hx_u : x = 1 - u := by simp [u]
        rw [hx_u]
        simp only [A]
        field_simp [hdenPos.ne']
        ring
      linarith
  · have hsin : Real.sin (Real.pi / (1 - x)) ≤ 1 := Real.sin_le_one _
    have hupper : nonconvergentMap x ≤ x + A := by
      rw [hTeq]
      nlinarith
    have hrem : 0 < u / (2 * u + 1) := div_pos hu0 hdenPos
    have hlt1 : x + A = 1 - u / (2 * u + 1) := by
      have hx_u : x = 1 - u := by simp [u]
      rw [hx_u]
      simp only [A]
      field_simp [hdenPos.ne']
      ring
    linarith

/-- Every point $x_{n+1} = \frac{4(n+1) - 1}{4(n+1) + 1}$ belongs to $I = [1/2, 1)$. -/
theorem nonconvergentOrbitSeq_mem (n : ℕ) :
    nonconvergentOrbitSeq n ∈ nonconvergentInterval := by
  simp only [mem_nonconvergentInterval_iff, nonconvergentOrbitSeq]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden : 0 < 4 * ((n : ℝ) + 1) + 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ zero_lt_two hden]
    linarith
  · rw [div_lt_one hden]
    linarith

/-- $T(x_{n+1}) = x_{n+2}$ for every $n \in \mathbb{N}$. -/
theorem nonconvergentMap_nonconvergentOrbitSeq (n : ℕ) :
    nonconvergentMap (nonconvergentOrbitSeq n) = nonconvergentOrbitSeq (n + 1) := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by simp only [m]; positivity
  have hd1 : 0 < 4 * m + 1 := by linarith
  have hd2 : 0 < 4 * m + 5 := by linarith
  have hseq_n : nonconvergentOrbitSeq n = (4 * m - 1) / (4 * m + 1) := rfl
  have hseq_succ : nonconvergentOrbitSeq (n + 1) = (4 * m + 3) / (4 * m + 5) := by
    simp only [nonconvergentOrbitSeq, m]
    push_cast
    ring_nf
  have h1sub : 1 - nonconvergentOrbitSeq n = 2 / (4 * m + 1) := by
    rw [hseq_n]
    field_simp [hd1.ne']
    ring
  have harg : Real.pi / (1 - nonconvergentOrbitSeq n) =
      Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [h1sub]
    push_cast
    simp only [m]
    field_simp
    ring
  have hsin : Real.sin (Real.pi / (1 - nonconvergentOrbitSeq n)) = 1 := by
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hnum : nonconvergentOrbitSeq n - 1 = -2 / (4 * m + 1) := by
    rw [hseq_n]
    field_simp [hd1.ne']
    ring
  have hden : 2 * nonconvergentOrbitSeq n - 3 = -(4 * m + 5) / (4 * m + 1) := by
    rw [hseq_n]
    field_simp [hd1.ne']
    ring
  simp only [nonconvergentMap]
  rw [hsin, mul_one, hnum, hden, hseq_n, hseq_succ]
  field_simp [hd1.ne', hd2.ne']
  ring

/-- The orbit of $x_1 = 3 / 5$ under $T$ is given by $T^{[n]}(3/5) = x_{n+1}$. -/
theorem iterate_nonconvergentMap_three_fifths (n : ℕ) :
    nonconvergentMap^[n] (3 / 5) = nonconvergentOrbitSeq n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, nonconvergentMap_nonconvergentOrbitSeq]

/-- $\lim_{n \to \infty} x_{n+1} = 1 \notin I$. -/
theorem tendsto_nonconvergentOrbitSeq :
    Tendsto nonconvergentOrbitSeq atTop (𝓝 1) := by
  have hrewrite : nonconvergentOrbitSeq = fun n : ℕ ↦ 1 - 2 / (4 * ((n : ℝ) + 1) + 1) := by
    ext n
    have hd : (4 * ((n : ℝ) + 1) + 1) ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [nonconvergentOrbitSeq]
    field_simp [hd]
    ring
  rw [hrewrite]
  have hden : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 1) + 1) atTop atTop := by
    refine tendsto_atTop_add_const_right atTop 1 ?_
    refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) ?_
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ ↦ 2 / (4 * ((n : ℝ) + 1) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa only [sub_zero] using tendsto_const_nhds.sub hzero

end InvarianceAndOrbit

section FailureOfConvergence

/-- There is no complete (equivalently closed in $\mathbb{R}$) $T$-invariant subset $S \subseteq I$
containing $3 / 5$. -/
theorem no_complete_invariant_subset_containing_three_fifths :
    ∀ S ⊆ nonconvergentInterval, (3 / 5 : ℝ) ∈ S → Set.MapsTo nonconvergentMap S S →
      IsComplete S → False := by
  intro S hSI h35 hmap hcomp
  have horbit : ∀ n : ℕ, nonconvergentOrbitSeq n ∈ S := by
    intro n
    rw [← iterate_nonconvergentMap_three_fifths n]
    exact hmap.iterate n h35
  have h1mem : (1 : ℝ) ∈ S :=
    hcomp.isClosed.mem_of_tendsto tendsto_nonconvergentOrbitSeq (Eventually.of_forall horbit)
  exact lt_irrefl (1 : ℝ) (hSI h1mem).2

lemma isComplete_image_subtype {X : Type*} [MetricSpace X] {U : Set X} {S : Set U}
    (hcomp : IsComplete S) :
    IsComplete (Subtype.val '' S) := by
  intro f hf hle
  have hcomap : Filter.comap (Subtype.val : U → X) f ≤ 𝓟 S := by
    intro A hA
    rw [Filter.mem_comap]
    refine ⟨Subtype.val '' A, hle (Set.image_mono hA), ?_⟩
    rintro u ⟨v, hvA, hvu⟩
    exact Subtype.ext hvu ▸ hvA
  have hmap_eq : Filter.map (Subtype.val : U → X) (Filter.comap Subtype.val f) = f :=
    Filter.map_comap_of_mem (hle (Set.image_subset_range Subtype.val S))
  have hcauchy_comap : Cauchy (Filter.comap (Subtype.val : U → X) f) := by
    rw [Metric.cauchy_iff] at hf ⊢
    refine ⟨?_, fun ε hε ↦ ?_⟩
    · refine ⟨fun hbot ↦ ?_⟩
      have hne := hf.1
      rw [← hmap_eq, hbot, Filter.map_bot] at hne
      exact hne.ne rfl
    · obtain ⟨s, hs, hdiam⟩ := hf.2 ε hε
      exact ⟨Subtype.val ⁻¹' s, Filter.preimage_mem_comap hs, fun x hx y hy ↦ hdiam x hx y hy⟩
  obtain ⟨z, hzS, hzlim⟩ := hcomp _ hcauchy_comap hcomap
  refine ⟨z.1, ⟨z, hzS, rfl⟩, ?_⟩
  rw [← hmap_eq]
  exact (continuous_subtype_val.tendsto z).comp hzlim

/-- No closed cover of $I$ satisfies the complete $T$-invariant cover condition of Theorem 6
(`\label{t3}`, `exists_closed_cover_universalIterativeContraction_iff`). -/
theorem no_closed_cover_universalIterativeContraction_nonconvergentInterval (k : ℝ) :
    ¬ ∃ 𝒞 : Set (Set nonconvergentInterval), ⋃₀ 𝒞 = Set.univ ∧
        ∀ S ∈ 𝒞, IsClosed S ∧
          ∃ hS : Set.MapsTo
            (mapsTo_nonconvergentMap.restrict nonconvergentMap
              nonconvergentInterval nonconvergentInterval) S S,
            IsComplete S ∧
              IsUniversalIterativeContraction k
                (hS.restrict
                  (mapsTo_nonconvergentMap.restrict nonconvergentMap
                    nonconvergentInterval nonconvergentInterval) S S) := by
  rintro ⟨𝒞, hcov, h𝒞⟩
  let x₀ : nonconvergentInterval := ⟨3 / 5, by simpa using nonconvergentOrbitSeq_mem 0⟩
  have hx₀ : x₀ ∈ ⋃₀ 𝒞 := by rw [hcov]; trivial
  obtain ⟨S, hS𝒞, hx₀S⟩ := Set.mem_sUnion.mp hx₀
  obtain ⟨_, hmap, hcomp, _⟩ := h𝒞 S hS𝒞
  refine no_complete_invariant_subset_containing_three_fifths
    (Subtype.val '' S) (Subtype.coe_image_subset nonconvergentInterval S)
    ⟨x₀, hx₀S, rfl⟩ ?_ (isComplete_image_subtype hcomp)
  rintro _ ⟨y, hyS, rfl⟩
  exact ⟨_, hmap hyS, rfl⟩

/-- The explicit orbit starting at $3 / 5 \in I$ does not converge to any fixed point of $T$ in
$I$. -/
theorem not_tendsto_fixedPt_nonconvergentMap_three_fifths :
    ¬ ∃ α ∈ nonconvergentInterval,
      IsFixedPt nonconvergentMap α ∧
        Tendsto (fun n ↦ nonconvergentMap^[n] (3 / 5)) atTop (𝓝 α) := by
  rintro ⟨α, hαI, _, hαlim⟩
  have horbitLim : Tendsto (fun n ↦ nonconvergentMap^[n] (3 / 5)) atTop (𝓝 1) := by
    simpa only [iterate_nonconvergentMap_three_fifths] using tendsto_nonconvergentOrbitSeq
  have hαeq : α = 1 := tendsto_nhds_unique hαlim horbitLim
  exact lt_irrefl (1 : ℝ) (hαeq ▸ hαI.2)

/-- **Example 4**: There exists $x \in I = [1/2, 1)$ such that $\{T^{[n]} x\}_{n=0}^\infty$ does
not converge to any fixed point of $T$ in $I$. -/
theorem exists_not_tendsto_fixedPt_nonconvergentMap :
    ∃ x ∈ nonconvergentInterval, ¬ ∃ α ∈ nonconvergentInterval,
      IsFixedPt nonconvergentMap α ∧ Tendsto (fun n ↦ nonconvergentMap^[n] x) atTop (𝓝 α) := by
  by_contra hnot
  push Not at hnot
  let TI : nonconvergentInterval → nonconvergentInterval :=
    mapsTo_nonconvergentMap.restrict nonconvergentMap
      nonconvergentInterval nonconvergentInterval
  have hconv : ∀ x : nonconvergentInterval, ∃ α : nonconvergentInterval,
      IsFixedPt TI α ∧ Tendsto (fun n ↦ TI^[n] x) atTop (𝓝 α) := by
    intro x
    obtain ⟨α, hαI, hαfix, hαlim⟩ := hnot x.1 x.2
    refine ⟨⟨α, hαI⟩, Subtype.ext hαfix, ?_⟩
    rw [tendsto_subtype_rng]
    have hval : (fun n ↦ (TI^[n] x).1) = fun n ↦ nonconvergentMap^[n] x.1 := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih => simp only [iterate_succ_apply', TI, MapsTo.val_restrict_apply, ih]
    simpa only [hval] using hαlim
  have hcover :=
    (exists_closed_cover_universalIterativeContraction_iff
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) TI).mpr hconv
  exact no_closed_cover_universalIterativeContraction_nonconvergentInterval (1 / 2) hcover

end FailureOfConvergence

end Papers.arxiv_2601_10669
