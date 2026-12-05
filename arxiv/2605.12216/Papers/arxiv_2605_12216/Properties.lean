module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kamil Otal, "Angle Between Two Vectors over Finite Fields and an Application to Projective Unique
Decoding", arXiv:2605.12216 (v1), https://arxiv.org/abs/2605.12216. Original paper copyright (c)
2026 Kamil Otal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2605_12216.Defs

/-!
# Properties of the Hamming Angle

This module formalizes Section 4 (`\label{sec:properties}`) of Kamil Otal, *"Angle Between Two
Vectors over Finite Fields and an Application to Projective Unique Decoding"*
(`arXiv:2605.12216v1`).

## Main declarations

* `Papers.arxiv_2605_12216.projectiveHammingAngle`: the projective Hamming angle
  $\overline{\mathrm{angle}_H}([u], [v]) := \mathrm{angle}_H(u, v)$ on $\mathbb{P}(F^\iota)$.
* `Papers.arxiv_2605_12216.projectiveHammingAngle_mk`,
  `Papers.arxiv_2605_12216.projectiveHammingAngle_eq_zero_iff`,
  `Papers.arxiv_2605_12216.projectiveHammingAngle_comm`,
  `Papers.arxiv_2605_12216.projectiveHammingAngle_triangle`,
  `Papers.arxiv_2605_12216.projectiveHammingAngle_metric_properties`,
  `Papers.arxiv_2605_12216.projectiveHammingAngle_int_metric_properties`,
  `Papers.arxiv_2605_12216.projectiveHammingMetricSpace`: well-definedness, metric axioms, and
  `MetricSpace (Projectivization F (ι → F))` structure for $\overline{\mathrm{angle}_H}$.
* `Papers.arxiv_2605_12216.jointZeroCount`, `Papers.arxiv_2605_12216.leftNonzeroCount`,
  `Papers.arxiv_2605_12216.rightNonzeroCount`, `Papers.arxiv_2605_12216.ratioMatchCount`: the
  coordinate partition counters $N_0$, $N_1$, $N_2$, and $A_c$.
* `Papers.arxiv_2605_12216.ratioMatchCount_eq_card_div`,
  `Papers.arxiv_2605_12216.jointZeroCount_add_left_add_right_add_sum_ratioMatchCount`,
  `Papers.arxiv_2605_12216.hammingAgreement_units_smul_eq`,
  `Papers.arxiv_2605_12216.hammingDist_units_smul_eq_card_sub`,
  `Papers.arxiv_2605_12216.hammingAngle_eq_card_sub_jointZeroCount_sub_sup'`,
  `Papers.arxiv_2605_12216.singlePassRatioScan`,
  `Papers.arxiv_2605_12216.singlePassRatioScan_divs_le`,
  `Papers.arxiv_2605_12216.fastHammingAngle`,
  `Papers.arxiv_2605_12216.fastHammingAngle_eq_hammingAngle`: ratio-bucket partition identities
  and the computable single-pass $O(n)$ algorithm computing $\mathrm{angle}_H(u, v)$ with at most
  $n$ field divisions.
* `Papers.arxiv_2605_12216.hammingAngle_eq_card_iff`,
  `Papers.arxiv_2605_12216.hammingAngle_le_card_sub_one_iff`,
  `Papers.arxiv_2605_12216.hammingAngle_le_card_sub_one_or_eq_card`: extremal characterization
  of $\mathrm{angle}_H(u, v) = |\iota|$ versus $\le |\iota| - 1$.
* `Papers.arxiv_2605_12216.hammingAngle_eq_card_sub_jointZeroCount_of_disjoint`,
  `Papers.arxiv_2605_12216.hammingAngle_eq_add_hammingNorm_of_disjoint`,
  `Papers.arxiv_2605_12216.hammingAngle_eq_card_iff_disjoint_and_union_eq_univ`,
  `Papers.arxiv_2605_12216.exists_disjoint_support_hammingAngle_lt_card`: disjoint-support
  formulas, exact partition characterization of the maximum angle, and counterexample showing that
  disjoint support alone does not force $\mathrm{angle}_H(u, v) = |\iota|$.
* `Papers.arxiv_2605_12216.hammingAngle_eq_hammingDist_of_subsingleton_units`,
  `Papers.arxiv_2605_12216.hammingAngle_zmod_two`: binary specialization ($q = 2$).
* `Papers.arxiv_2605_12216.exampleF3U`, `Papers.arxiv_2605_12216.exampleF3V`,
  `Papers.arxiv_2605_12216.hammingDist_exampleF3_one`,
  `Papers.arxiv_2605_12216.hammingDist_exampleF3_two`,
  `Papers.arxiv_2605_12216.hammingAngle_exampleF3`,
  `Papers.arxiv_2605_12216.dotProduct_exampleF3`,
  `Papers.arxiv_2605_12216.hammingAngle_exampleF3_lt_card`: concrete computation in
  $\mathbb{F}_3^3$.
* `Papers.arxiv_2605_12216.dotProduct_eq_zero_of_hammingAngle_eq_card`,
  `Papers.arxiv_2605_12216.exists_dotProduct_eq_zero_and_hammingAngle_lt_card`: one-way
  implication $\mathrm{angle}_H(u, v) = |\iota| \implies u \cdot v = 0$ and failure of its
  converse.

## Source correspondence

* Section 4.1 & Proposition 4.1 (`\label{ssec:projective}`, `\label{prop:projective-metric}`,
  `Angle.tex`, lines 268–293): `projectiveHammingAngle`, `projectiveHammingAngle_mk`,
  `projectiveHammingAngle_eq_zero_iff`, `projectiveHammingAngle_comm`,
  `projectiveHammingAngle_triangle`, `projectiveHammingAngle_metric_properties`,
  `projectiveHammingAngle_int_metric_properties`, `projectiveHammingMetricSpace`.
* Section 4.2 & Proposition 4.3 (`\label{ssec:computation}`, `\label{prop:fast-compute}`,
  `Angle.tex`, lines 295–326): `jointZeroCount`, `leftNonzeroCount`, `rightNonzeroCount`,
  `ratioMatchCount`, `ratioMatchCount_eq_card_div`,
  `jointZeroCount_add_left_add_right_add_sum_ratioMatchCount`,
  `hammingAgreement_units_smul_eq`, `hammingDist_units_smul_eq_card_sub`,
  `hammingAngle_eq_card_sub_jointZeroCount_sub_sup'`, `singlePassRatioScan`,
  `singlePassRatioScan_divs_le`, `fastHammingAngle`, `fastHammingAngle_eq_hammingAngle`.
* Section 4.3 & Proposition 4.4 (`\label{ssec:examples}`, `\label{prop:max-angle}`, `Angle.tex`,
  lines 328–346): `hammingAngle_eq_card_iff`, `hammingAngle_le_card_sub_one_iff`,
  `hammingAngle_le_card_sub_one_or_eq_card`.
* Example 4.5 (`Angle.tex`, lines 348–353): `hammingAngle_eq_hammingDist_of_subsingleton_units`,
  `hammingAngle_zmod_two`.
* Example 4.6 (`\label{ex:f3}`, `Angle.tex`, lines 355–365): `exampleF3U`, `exampleF3V`,
  `hammingDist_exampleF3_one`, `hammingDist_exampleF3_two`, `hammingAngle_exampleF3`,
  `dotProduct_exampleF3`, `hammingAngle_exampleF3_lt_card`.
* Section 4.4 (`\label{ssec:differences}`, `Angle.tex`, lines 367–391):
  `dotProduct_eq_zero_of_hammingAngle_eq_card`,
  `exists_dotProduct_eq_zero_and_hammingAngle_lt_card`,
  `hammingAngle_eq_card_sub_jointZeroCount_of_disjoint`,
  `hammingAngle_eq_add_hammingNorm_of_disjoint`,
  `hammingAngle_eq_card_iff_disjoint_and_union_eq_univ`,
  `exists_disjoint_support_hammingAngle_lt_card`.
-/

public section

namespace Papers.arxiv_2605_12216

/-! ### Subsection 4.1: Projective-space interpretation (`\label{ssec:projective}`) -/

section ProjectiveSpace

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The **projective Hamming angle**
$\overline{\mathrm{angle}_H}([u], [v]) := \mathrm{angle}_H(u, v)$ on the projectivization
$\mathbb{P}(F^\iota)$. -/
noncomputable def projectiveHammingAngle (p q : Projectivization F (ι → F)) : ℕ :=
  hammingAngle p.rep q.rep

/-- Unfolding lemma for `projectiveHammingAngle`. -/
theorem projectiveHammingAngle_def (p q : Projectivization F (ι → F)) :
    projectiveHammingAngle p q = hammingAngle p.rep q.rep := by
  rfl

/-- Well-definedness of `projectiveHammingAngle` on projective equivalence classes:
$\overline{\mathrm{angle}_H}([u], [v]) = \mathrm{angle}_H(u, v)$ for any nonzero representatives
$u, v \in F^\iota \setminus \{0\}$. -/
@[simp, grind =]
theorem projectiveHammingAngle_mk {u v : ι → F} (hu : u ≠ 0) (hv : v ≠ 0) :
    projectiveHammingAngle (Projectivization.mk F u hu) (Projectivization.mk F v hv) =
      hammingAngle u v := by
  rw [projectiveHammingAngle_def]
  obtain ⟨α, hα⟩ := Projectivization.exists_smul_eq_mk_rep F u hu
  obtain ⟨β, hβ⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [← hα, ← hβ]
  exact hammingAngle_units_smul α β u v

/-- The projective Hamming angle of any projective point with itself is $0$. -/
@[simp, grind =]
theorem projectiveHammingAngle_self (p : Projectivization F (ι → F)) :
    projectiveHammingAngle p p = 0 := by
  rw [projectiveHammingAngle_def, hammingAngle_self]

/-- **Identity of indiscernibles** on $\mathbb{P}(F^\iota)$: the projective Hamming angle
$\overline{\mathrm{angle}_H}(p, q)$ vanishes if and only if $p = q$. -/
theorem projectiveHammingAngle_eq_zero_iff (p q : Projectivization F (ι → F)) :
    projectiveHammingAngle p q = 0 ↔ p = q := by
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  rw [projectiveHammingAngle_mk, hammingAngle_eq_zero_iff, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [Units.smul_def, hc]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc, Units.smul_def]⟩

/-- **Symmetry** of the projective Hamming angle on $\mathbb{P}(F^\iota)$. -/
theorem projectiveHammingAngle_comm (p q : Projectivization F (ι → F)) :
    projectiveHammingAngle p q = projectiveHammingAngle q p := by
  rw [projectiveHammingAngle_def, projectiveHammingAngle_def, hammingAngle_comm]

/-- **Triangle inequality** for the projective Hamming angle on $\mathbb{P}(F^\iota)$. -/
theorem projectiveHammingAngle_triangle (p q r : Projectivization F (ι → F)) :
    projectiveHammingAngle p r ≤ projectiveHammingAngle p q + projectiveHammingAngle q r :=
  hammingAngle_triangle p.rep q.rep r.rep

/-- The projective Hamming angle is bounded above by the dimension $|\iota|$. -/
theorem projectiveHammingAngle_le_card (p q : Projectivization F (ι → F)) :
    projectiveHammingAngle p q ≤ Fintype.card ι :=
  hammingAngle_le_card p.rep q.rep

/-- Combined metric axioms for $\overline{\mathrm{angle}_H}$ on $\mathbb{P}(F^\iota)$:
identity of indiscernibles, symmetry, and the triangle inequality. -/
theorem projectiveHammingAngle_metric_properties (p q r : Projectivization F (ι → F)) :
    (projectiveHammingAngle p q = 0 ↔ p = q) ∧
      projectiveHammingAngle p q = projectiveHammingAngle q p ∧
      projectiveHammingAngle p r ≤ projectiveHammingAngle p q + projectiveHammingAngle q r :=
  ⟨projectiveHammingAngle_eq_zero_iff p q,
    projectiveHammingAngle_comm p q,
    projectiveHammingAngle_triangle p q r⟩

/-- Integer-valued metric axioms for $\overline{\mathrm{angle}_H}$ on
$\mathbb{P}(F^\iota)$. -/
theorem projectiveHammingAngle_int_metric_properties (p q r : Projectivization F (ι → F)) :
    ((projectiveHammingAngle p q : ℤ) = 0 ↔ p = q) ∧
      (projectiveHammingAngle p q : ℤ) = (projectiveHammingAngle q p : ℤ) ∧
      (projectiveHammingAngle p r : ℤ) ≤
        (projectiveHammingAngle p q : ℤ) + (projectiveHammingAngle q r : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [projectiveHammingAngle_eq_zero_iff]
  · exact mod_cast projectiveHammingAngle_comm p q
  · exact mod_cast projectiveHammingAngle_triangle p q r

/-- Mathlib `MetricSpace` structure on $\mathbb{P}(F^\iota)$ with distance
$\mathrm{dist}(p, q) = (\overline{\mathrm{angle}_H}(p, q) : \mathbb{R})$. -/
@[instance_reducible]
noncomputable def projectiveHammingMetricSpace :
    MetricSpace (Projectivization F (ι → F)) where
  dist p q := (projectiveHammingAngle p q : ℝ)
  dist_self p := by simp
  dist_comm p q := by exact mod_cast projectiveHammingAngle_comm p q
  dist_triangle p q r := by exact mod_cast projectiveHammingAngle_triangle p q r
  eq_of_dist_eq_zero {p q} h := by
    have h0 : projectiveHammingAngle p q = 0 := by exact_mod_cast h
    exact (projectiveHammingAngle_eq_zero_iff p q).mp h0

/-- The distance in `projectiveHammingMetricSpace` is the real cast of `projectiveHammingAngle`. -/
theorem projectiveHammingMetricSpace_dist_eq (p q : Projectivization F (ι → F)) :
    @Dist.dist _ projectiveHammingMetricSpace.toDist p q = (projectiveHammingAngle p q : ℝ) := by
  rfl

end ProjectiveSpace

/-! ### Subsection 4.2: Efficient computation of $\mathrm{angle}_H$ (`\label{ssec:computation}`) -/

section EfficientComputation

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The joint-zero coordinate counter
$N_0(u, v) := |\{i \in \iota : u_i = 0 \text{ and } v_i = 0\}|$. -/
def jointZeroCount (u v : ι → F) : ℕ :=
  (Finset.univ.filter fun i ↦ u i = 0 ∧ v i = 0).card

/-- Unfolding lemma for `jointZeroCount`. -/
theorem jointZeroCount_def (u v : ι → F) :
    jointZeroCount u v = (Finset.univ.filter fun i ↦ u i = 0 ∧ v i = 0).card := by
  rfl

/-- The left-nonzero / right-zero coordinate counter
$N_1(u, v) := |\{i \in \iota : u_i \neq 0 \text{ and } v_i = 0\}|$. -/
def leftNonzeroCount (u v : ι → F) : ℕ :=
  (Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i = 0).card

/-- Unfolding lemma for `leftNonzeroCount`. -/
theorem leftNonzeroCount_def (u v : ι → F) :
    leftNonzeroCount u v = (Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i = 0).card := by
  rfl

/-- The left-zero / right-nonzero coordinate counter
$N_2(u, v) := |\{i \in \iota : u_i = 0 \text{ and } v_i \neq 0\}|$. -/
def rightNonzeroCount (u v : ι → F) : ℕ :=
  (Finset.univ.filter fun i ↦ u i = 0 ∧ v i ≠ 0).card

/-- Unfolding lemma for `rightNonzeroCount`. -/
theorem rightNonzeroCount_def (u v : ι → F) :
    rightNonzeroCount u v = (Finset.univ.filter fun i ↦ u i = 0 ∧ v i ≠ 0).card := by
  rfl

/-- The ratio-match coordinate counter
$A_c(u, v) := |\{i \in \iota : u_i \neq 0,\; v_i \neq 0,\; u_i = c v_i\}|$ for $c \in F^\times$. -/
def ratioMatchCount (u v : ι → F) (c : Fˣ) : ℕ :=
  (Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i ≠ 0 ∧ u i = (c : F) * v i).card

/-- Unfolding lemma for `ratioMatchCount`. -/
theorem ratioMatchCount_def (u v : ι → F) (c : Fˣ) :
    ratioMatchCount u v c =
      (Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i ≠ 0 ∧ u i = (c : F) * v i).card := by
  rfl

/-- Ratio characterization of $A_c$: whenever $u_i \neq 0$ and $v_i \neq 0$, the condition
$u_i = c v_i$ is equivalent to the ratio equality $u_i / v_i = c$. -/
theorem ratioMatchCount_eq_card_div (u v : ι → F) (c : Fˣ) :
    ratioMatchCount u v c =
      (Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i ≠ 0 ∧ u i / v i = (c : F)).card := by
  rw [ratioMatchCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ ↦ and_congr_right fun hv ↦ (div_eq_iff hv).symm

/-- Over a finite field $F$, the sum of the ratio-match counters $\sum_{c \in F^\times} A_c(u, v)$
equals the number of coordinates where both $u_i$ and $v_i$ are nonzero. -/
theorem sum_ratioMatchCount_eq_card_both_nonzero [Fintype F] (u v : ι → F) :
    ∑ c : Fˣ, ratioMatchCount u v c =
      (Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i ≠ 0).card := by
  simp_rw [ratioMatchCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hu : u i = 0
  · simp [hu]
  · by_cases hv : v i = 0
    · simp [hv]
    · simp only [ne_eq, hu, hv, not_false_eq_true, true_and, ↓reduceIte]
      let c₀ : Fˣ := Units.mk0 (u i) hu * (Units.mk0 (v i) hv)⁻¹
      have hc₀ : ∀ c : Fˣ, u i = (c : F) * v i ↔ c = c₀ := by
        intro c
        rw [Units.ext_iff, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0,
          ← div_eq_mul_inv, eq_div_iff hv, eq_comm]
      simp_rw [hc₀]
      simp

/-- The four coordinate partition counters $N_0$, $N_1$, $N_2$, and $(A_c)_{c \in F^\times}$
partition the index set $\iota$:
$$N_0 + N_1 + N_2 + \sum_{c \in F^\times} A_c = |\iota|.$$ -/
theorem jointZeroCount_add_left_add_right_add_sum_ratioMatchCount [Fintype F] (u v : ι → F) :
    jointZeroCount u v + leftNonzeroCount u v + rightNonzeroCount u v +
      ∑ c : Fˣ, ratioMatchCount u v c = Fintype.card ι := by
  rw [sum_ratioMatchCount_eq_card_both_nonzero, jointZeroCount_def, leftNonzeroCount_def,
    rightNonzeroCount_def]
  simp_rw [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.card_univ]
  have hcard : (Finset.univ : Finset ι).card = ∑ _i : ι, 1 := by simp
  rw [hcard]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hu : u i = 0 <;> by_cases hv : v i = 0 <;> simp [hu, hv]

/-- For each unit scalar $c \in F^\times$, the agreement count $\mathrm{agr}(u, c v)$ decomposes as
$N_0(u, v) + A_c(u, v)$. -/
theorem hammingAgreement_units_smul_eq (u v : ι → F) (c : Fˣ) :
    hammingAgreement u ((c : F) • v) = jointZeroCount u v + ratioMatchCount u v c := by
  rw [hammingAgreement_def, jointZeroCount_def, ratioMatchCount_def]
  simp_rw [Finset.card_filter, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hu : u i = 0 <;> by_cases hv : v i = 0
  · simp [hu, hv]
  · have hne : (c : F) * v i ≠ 0 := mul_ne_zero c.ne_zero hv
    simp [hu, hv, hne.symm]
  · simp [hu, hv]
  · simp [hu, hv]

/-- For every unit scalar $c \in F^\times$,
$$d_H(u, c v) = |\iota| - N_0(u, v) - A_c(u, v).$$ -/
theorem hammingDist_units_smul_eq_card_sub (u v : ι → F) (c : Fˣ) :
    hammingDist u ((c : F) • v) =
      Fintype.card ι - jointZeroCount u v - ratioMatchCount u v c := by
  rw [hammingDist_eq_card_sub_hammingAgreement, hammingAgreement_units_smul_eq, Nat.sub_sub]

/-- Over a finite field $F$, the Hamming angle equals $|\iota|$ minus the joint-zero counter
$N_0(u, v)$ and the maximum ratio-match counter $\max_{c \in F^\times} A_c(u, v)$:
$$\mathrm{angle}_H(u, v) = |\iota| - N_0(u, v) - \max_{c \in F^\times} A_c(u, v).$$ -/
theorem hammingAngle_eq_card_sub_jointZeroCount_sub_sup' [Fintype F] (u v : ι → F) :
    hammingAngle u v =
      Fintype.card ι - jointZeroCount u v -
        Finset.univ.sup' Finset.univ_nonempty (fun c : Fˣ ↦ ratioMatchCount u v c) := by
  apply le_antisymm
  · obtain ⟨c, -, hc⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun c : Fˣ ↦ ratioMatchCount u v c)
    rw [hc, ← hammingDist_units_smul_eq_card_sub]
    exact hammingAngle_le_hammingDist_units_smul u v c
  · obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
    rw [← hc, hammingDist_units_smul_eq_card_sub]
    exact Nat.sub_le_sub_left
      (Finset.le_sup' (fun c : Fˣ ↦ ratioMatchCount u v c) (Finset.mem_univ c)) _

end EfficientComputation

section SinglePassAlgorithm

private lemma length_filter_ofFn_eq_card_filter {F : Type*} {n : ℕ} (u v : Fin n → F)
    (P : F → F → Prop) [DecidablePred fun p : F × F ↦ P p.1 p.2]
    [DecidablePred fun i : Fin n ↦ P (u i) (v i)] :
    ((List.ofFn fun i : Fin n ↦ (u i, v i)).filter fun p ↦ decide (P p.1 p.2)).length =
      (Finset.univ.filter fun i : Fin n ↦ P (u i) (v i)).card := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  have hcomp :
      ((fun p : F × F ↦ decide (P p.1 p.2)) ∘ fun i : Fin n ↦ (u i, v i)) =
        (fun i : Fin n ↦ decide (P (u i) (v i))) := by
    funext i
    simp
  rw [hcomp]
  have hnodup : ((List.finRange n).filter fun i : Fin n ↦ decide (P (u i) (v i))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

variable {F : Type*} [Field F] [DecidableEq F]

/-- Single-pass coordinate scan computing the joint-zero count $N_0$, the ratio-frequency map
indexed by $u_i / v_i$, the running maximum ratio multiplicity, and the count of field divisions
performed. Each pair `(a, b)` is visited once with at most one field division and one counter
update, independent of $|F|$. -/
def singlePassRatioScan : List (F × F) → ℕ × (F → ℕ) × ℕ × ℕ
  | [] => (0, fun _ ↦ 0, 0, 0)
  | (a, b) :: rest =>
    let res := singlePassRatioScan rest
    if a = 0 ∧ b = 0 then
      (res.1 + 1, res.2.1, res.2.2.1, res.2.2.2)
    else if a ≠ 0 ∧ b ≠ 0 then
      let r := a / b
      let newCount := res.2.1 r + 1
      (res.1, Function.update res.2.1 r newCount, max res.2.2.1 newCount, res.2.2.2 + 1)
    else
      res

/-- The single-pass ratio scan performs at most `l.length` field divisions. -/
theorem singlePassRatioScan_divs_le (l : List (F × F)) :
    (singlePassRatioScan l).2.2.2 ≤ l.length := by
  induction l with
  | nil => simp [singlePassRatioScan]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [singlePassRatioScan, ha, hb] <;> omega

private lemma singlePassRatioScan_jointZeros (l : List (F × F)) :
    (singlePassRatioScan l).1 =
      (l.filter fun p ↦ decide (p.1 = 0 ∧ p.2 = 0)).length := by
  induction l with
  | nil => simp [singlePassRatioScan]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [singlePassRatioScan, ha, hb, ih]

private lemma singlePassRatioScan_counts (l : List (F × F)) (c : Fˣ) :
    (singlePassRatioScan l).2.1 (c : F) =
      (l.filter fun p ↦ decide (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 = (c : F) * p.2)).length := by
  induction l with
  | nil => simp [singlePassRatioScan]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [singlePassRatioScan, ha, hb, ih]
    · simp [singlePassRatioScan, ha, hb, ih]
    · simp [singlePassRatioScan, ha, hb, ih]
    · have hdiv : (c : F) = a / b ↔ a = (c : F) * b := by
        rw [eq_div_iff hb, eq_comm]
      by_cases hrc : (c : F) = a / b
      · have heq : a = (c : F) * b := hdiv.mp hrc
        simp only [singlePassRatioScan, ha, hb, ↓reduceIte, ne_eq, not_false_eq_true,
          and_self, List.filter_cons]
        rw [hrc, Function.update_self, ← hrc]
        simp [heq, ih]
      · have hne : a ≠ (c : F) * b := fun h ↦ hrc (hdiv.mpr h)
        simp [singlePassRatioScan, ha, hb, hrc, hne, ih]

private lemma singlePassRatioScan_max_ge (l : List (F × F)) (c : Fˣ) :
    (singlePassRatioScan l).2.1 (c : F) ≤ (singlePassRatioScan l).2.2.1 := by
  induction l with
  | nil => simp [singlePassRatioScan]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simpa [singlePassRatioScan, ha, hb] using ih
    · simpa [singlePassRatioScan, ha, hb] using ih
    · simpa [singlePassRatioScan, ha, hb] using ih
    · simp only [singlePassRatioScan, ha, hb, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
      by_cases hrc : (c : F) = a / b
      · rw [hrc, Function.update_self]
        exact le_max_right _ _
      · rw [Function.update_of_ne hrc]
        exact ih.trans (le_max_left _ _)

private lemma singlePassRatioScan_max_eq_zero_or_exists (l : List (F × F)) :
    (singlePassRatioScan l).2.2.1 = 0 ∨
      ∃ c : Fˣ, (singlePassRatioScan l).2.1 (c : F) = (singlePassRatioScan l).2.2.1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simpa [singlePassRatioScan, ha, hb] using ih
    · simpa [singlePassRatioScan, ha, hb] using ih
    · simpa [singlePassRatioScan, ha, hb] using ih
    · simp only [singlePassRatioScan, ha, hb, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
      let c₀ : Fˣ := Units.mk0 a ha * (Units.mk0 b hb)⁻¹
      have hc₀ : (c₀ : F) = a / b := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, div_eq_mul_inv]
      by_cases hle : (singlePassRatioScan rest).2.2.1 ≤ (singlePassRatioScan rest).2.1 (a / b) + 1
      · right
        refine ⟨c₀, ?_⟩
        rw [hc₀, Function.update_self, max_eq_right hle]
      · have hlt : (singlePassRatioScan rest).2.1 (a / b) + 1 <
            (singlePassRatioScan rest).2.2.1 := Nat.lt_of_not_ge hle
        rcases ih with hzero | ⟨c, hc⟩
        · omega
        · right
          refine ⟨c, ?_⟩
          have hne : (c : F) ≠ a / b := by
            intro heq
            rw [heq] at hc
            omega
          rw [Function.update_of_ne hne, hc, max_eq_left hlt.le]

/-- Computable single-pass $O(n)$ algorithm for the Hamming angle $\mathrm{angle}_H(u, v)$ on
$F^n$ over any field $F$ with decidable equality: scans the $n$ coordinates once, performing at
most $n$ field divisions $u_i / v_i$ and counter updates without enumerating $F^\times$. -/
def fastHammingAngle {n : ℕ} (u v : Fin n → F) : ℕ :=
  let res := singlePassRatioScan (List.ofFn fun i : Fin n ↦ (u i, v i))
  n - res.1 - res.2.2.1

/-- Unfolding lemma for `fastHammingAngle`. -/
theorem fastHammingAngle_def {n : ℕ} (u v : Fin n → F) :
    fastHammingAngle u v =
      n - (singlePassRatioScan (List.ofFn fun i : Fin n ↦ (u i, v i))).1 -
        (singlePassRatioScan (List.ofFn fun i : Fin n ↦ (u i, v i))).2.2.1 := by
  rfl

/-- Correctness of the single-pass $O(n)$ algorithm: for any field $F$ and vectors
$u, v \in F^n$, `fastHammingAngle u v` equals `hammingAngle u v`. -/
theorem fastHammingAngle_eq_hammingAngle {n : ℕ} (u v : Fin n → F) :
    fastHammingAngle u v = hammingAngle u v := by
  let l := List.ofFn fun i : Fin n ↦ (u i, v i)
  have hN0 : (singlePassRatioScan l).1 = jointZeroCount u v := by
    rw [singlePassRatioScan_jointZeros, jointZeroCount_def]
    exact length_filter_ofFn_eq_card_filter u v (fun a b ↦ a = 0 ∧ b = 0)
  have hAc : ∀ c : Fˣ, (singlePassRatioScan l).2.1 (c : F) = ratioMatchCount u v c := by
    intro c
    rw [singlePassRatioScan_counts, ratioMatchCount_def]
    exact length_filter_ofFn_eq_card_filter u v (fun a b ↦ a ≠ 0 ∧ b ≠ 0 ∧ a = (c : F) * b)
  rw [fastHammingAngle_def]
  change n - (singlePassRatioScan l).1 - (singlePassRatioScan l).2.2.1 = hammingAngle u v
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
    rw [← hc, hammingDist_units_smul_eq_card_sub, Fintype.card_fin, hN0, ← hAc c]
    exact Nat.sub_le_sub_left (singlePassRatioScan_max_ge l c) _
  · rcases singlePassRatioScan_max_eq_zero_or_exists l with hzero | ⟨c, hc⟩
    · have h1 : ratioMatchCount u v 1 = 0 := by
        have hle := singlePassRatioScan_max_ge l 1
        rw [hAc 1, hzero] at hle
        exact Nat.le_zero.mp hle
      have hdist := hammingAngle_le_hammingDist_units_smul u v 1
      rw [hammingDist_units_smul_eq_card_sub, Fintype.card_fin, h1, ← hN0, ← hzero] at hdist
      exact hdist
    · have hdist := hammingAngle_le_hammingDist_units_smul u v c
      rw [hammingDist_units_smul_eq_card_sub, Fintype.card_fin, ← hAc c, hc, ← hN0] at hdist
      exact hdist

end SinglePassAlgorithm

/-! ### Subsection 4.3 & 4.4: Extremal values, small examples, and differences from Euclidean angle
(`\label{ssec:examples}`, `\label{ssec:differences}`) -/

section ExtremalAndDifferences

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The Hamming angle $\mathrm{angle}_H(u, v)$ achieves the maximum value $|\iota|$ if and only if
at every coordinate $i \in \iota$ exactly one of $u_i, v_i$ vanishes. -/
theorem hammingAngle_eq_card_iff {u v : ι → F} :
    hammingAngle u v = Fintype.card ι ↔ ∀ i : ι, (u i = 0 ↔ v i ≠ 0) := by
  have hle : hammingAngle u v ≤ Fintype.card ι := hammingAngle_le_card u v
  rw [le_antisymm_iff, and_iff_right hle, le_hammingAngle_iff]
  constructor
  · intro h i
    constructor
    · intro hui hvi
      have hdist := h 1
      have hadd := hammingDist_add_hammingAgreement u (((1 : Fˣ) : F) • v)
      have hagr : hammingAgreement u (((1 : Fˣ) : F) • v) = 0 := by omega
      rw [Units.val_one, one_smul, hammingAgreement_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hagr
      exact hagr (Finset.mem_univ i) (hui.trans hvi.symm)
    · intro hvi
      by_contra hui
      let c : Fˣ := Units.mk0 (u i) hui * (Units.mk0 (v i) hvi)⁻¹
      have hdist := h c
      have hadd := hammingDist_add_hammingAgreement u ((c : F) • v)
      have hagr : hammingAgreement u ((c : F) • v) = 0 := by omega
      rw [hammingAgreement_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hagr
      apply hagr (Finset.mem_univ i)
      simp only [Pi.smul_apply, smul_eq_mul, c, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0, mul_assoc, inv_mul_cancel₀ hvi, mul_one]
  · intro h c
    rw [hammingDist_eq_card_sub_hammingAgreement]
    have hagr : hammingAgreement u ((c : F) • v) = 0 := by
      rw [hammingAgreement_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hci
      simp only [Pi.smul_apply, smul_eq_mul] at hci
      by_cases hvi : v i = 0
      · have hui : u i = 0 := by rw [hci, hvi, mul_zero]
        exact (h i).mp hui hvi
      · have hui : u i = 0 := (h i).mpr hvi
        rw [hui] at hci
        exact mul_ne_zero c.ne_zero hvi hci.symm
    omega

/-- Over a nonempty index set $\iota$, $\mathrm{angle}_H(u, v) \le |\iota| - 1$ unless at every
position $i$ exactly one of $u_i, v_i$ vanishes. -/
theorem hammingAngle_le_card_sub_one_iff [Nonempty ι] {u v : ι → F} :
    hammingAngle u v ≤ Fintype.card ι - 1 ↔ ¬ ∀ i : ι, (u i = 0 ↔ v i ≠ 0) := by
  rw [← hammingAngle_eq_card_iff]
  have hle : hammingAngle u v ≤ Fintype.card ι := hammingAngle_le_card u v
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  omega

/-- Full extremal dichotomy for `hammingAngle`: either $\mathrm{angle}_H(u, v) \le |\iota| - 1$
(when some position has both $u_i, v_i$ zero or both nonzero), or
$\mathrm{angle}_H(u, v) = |\iota|$ (when at every position exactly one of $u_i, v_i$ vanishes). -/
theorem hammingAngle_le_card_sub_one_or_eq_card {u v : ι → F} :
    (hammingAngle u v ≤ Fintype.card ι - 1 ∧ ¬ ∀ i : ι, (u i = 0 ↔ v i ≠ 0)) ∨
      (hammingAngle u v = Fintype.card ι ∧ ∀ i : ι, (u i = 0 ↔ v i ≠ 0)) := by
  by_cases h : ∀ i : ι, (u i = 0 ↔ v i ≠ 0)
  · exact Or.inr ⟨hammingAngle_eq_card_iff.mpr h, h⟩
  · have : Nonempty ι := by
      by_contra! hempty
      exact h fun i ↦ (IsEmpty.false i).elim
    exact Or.inl ⟨hammingAngle_le_card_sub_one_iff.mpr h, h⟩

/-- When $u$ and $v$ have disjoint supports, every ratio-match counter $A_c(u, v)$ vanishes and
$\mathrm{angle}_H(u, v) = |\iota| - N_0(u, v)$. -/
theorem hammingAngle_eq_card_sub_jointZeroCount_of_disjoint {u v : ι → F}
    (hdisj : Disjoint (Function.support u) (Function.support v)) :
    hammingAngle u v = Fintype.card ι - jointZeroCount u v := by
  obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
  rw [← hc, hammingDist_units_smul_eq_card_sub]
  have hratio : ratioMatchCount u v c = 0 := by
    rw [ratioMatchCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨hui, hvi, _⟩
    exact Set.disjoint_left.mp hdisj hui hvi
  rw [hratio, Nat.sub_zero]

/-- When $u$ and $v$ have disjoint supports, the Hamming angle between them equals the sum of their
Hamming weights: $\mathrm{angle}_H(u, v) = \mathrm{wt}_H(u) + \mathrm{wt}_H(v)$. -/
theorem hammingAngle_eq_add_hammingNorm_of_disjoint {u v : ι → F}
    (hdisj : Disjoint (Function.support u) (Function.support v)) :
    hammingAngle u v = hammingNorm u + hammingNorm v := by
  rw [hammingAngle_eq_card_sub_jointZeroCount_of_disjoint hdisj]
  have hsum : jointZeroCount u v + (hammingNorm u + hammingNorm v) = Fintype.card ι := by
    rw [jointZeroCount_def, hammingNorm, hammingNorm]
    simp_rw [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.card_univ]
    have hcard : (Finset.univ : Finset ι).card = ∑ _i : ι, 1 := by simp
    rw [hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ¬ (u i ≠ 0 ∧ v i ≠ 0) := fun ⟨hui, hvi⟩ ↦ Set.disjoint_left.mp hdisj hui hvi
    by_cases hu : u i = 0 <;> by_cases hv : v i = 0 <;> simp_all
  omega

/-- The Hamming angle $\mathrm{angle}_H(u, v)$ achieves its maximum value $|\iota|$ if and only if
the supports of $u$ and $v$ partition the coordinate set $\iota$ (they are disjoint and their union
is all of $\iota$). -/
theorem hammingAngle_eq_card_iff_disjoint_and_union_eq_univ {u v : ι → F} :
    hammingAngle u v = Fintype.card ι ↔
      Disjoint (Function.support u) (Function.support v) ∧
        Function.support u ∪ Function.support v = Set.univ := by
  rw [hammingAngle_eq_card_iff, Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem,
    Set.eq_univ_iff_forall]
  simp only [Set.mem_inter_iff, Set.mem_union, Function.mem_support]
  constructor
  · intro h
    refine ⟨fun i ⟨hui, hvi⟩ ↦ hui ((h i).mpr hvi), fun i ↦ ?_⟩
    by_cases hui : u i = 0
    · exact Or.inr ((h i).mp hui)
    · exact Or.inl hui
  · rintro ⟨hdisj, hunion⟩ i
    constructor
    · intro hui
      rcases hunion i with h1 | h2
      · exact False.elim (h1 hui)
      · exact h2
    · intro hvi
      by_contra hui
      exact hdisj i ⟨hui, hvi⟩

/-- Over any field $F$ whose group of units $F^\times$ is trivial (`Subsingleton Fˣ`, i.e.,
$F \cong \mathbb{F}_2$), the Hamming angle reduces to the Hamming distance:
$\mathrm{angle}_H(u, v) = d_H(u, v)$. -/
theorem hammingAngle_eq_hammingDist_of_subsingleton_units [Subsingleton Fˣ] (u v : ι → F) :
    hammingAngle u v = hammingDist u v := by
  obtain ⟨c, hc⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
  rw [← hc, Subsingleton.elim c 1, Units.val_one, one_smul]

/-- Over $\mathbb{F}_2$ (`ZMod 2`), since $\mathbb{F}_2^\times = \{1\}$, the Hamming angle
coincides with the Hamming distance: $\mathrm{angle}_H(u, v) = d_H(u, v)$. -/
@[simp, grind =]
theorem hammingAngle_zmod_two (u v : ι → ZMod 2) :
    hammingAngle u v = hammingDist u v :=
  hammingAngle_eq_hammingDist_of_subsingleton_units u v

/-- If $\mathrm{angle}_H(u, v) = |\iota|$, then the standard dot product $u \cdot v$ vanishes
(since the supports of $u$ and $v$ are disjoint). -/
theorem dotProduct_eq_zero_of_hammingAngle_eq_card {u v : ι → F}
    (h : hammingAngle u v = Fintype.card ι) :
    dotProduct u v = 0 := by
  have hsupp := hammingAngle_eq_card_iff.mp h
  rw [dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hui : u i = 0
  · simp [hui]
  · have hvi : v i = 0 := not_not.mp ((hsupp i).not.mp hui)
    simp [hvi]

end ExtremalAndDifferences

/-! ### Concrete computations and counterexamples in $\mathbb{F}_3^3$ -/

/-- The first vector $u = (1, 2, 0) \in \mathbb{F}_3^3$. -/
def exampleF3U : Fin 3 → ZMod 3 := ![1, 2, 0]

/-- Unfolding lemma for `exampleF3U`. -/
theorem exampleF3U_def : exampleF3U = ![1, 2, 0] := by
  rfl

/-- The second vector $v = (1, 1, 2) \in \mathbb{F}_3^3$. -/
def exampleF3V : Fin 3 → ZMod 3 := ![1, 1, 2]

/-- Unfolding lemma for `exampleF3V`. -/
theorem exampleF3V_def : exampleF3V = ![1, 1, 2] := by
  rfl

/-- The vector $u = (1, 2, 0) \in \mathbb{F}_3^3$ is nonzero. -/
theorem exampleF3U_ne_zero : exampleF3U ≠ 0 := by
  decide

/-- The vector $v = (1, 1, 2) \in \mathbb{F}_3^3$ is nonzero. -/
theorem exampleF3V_ne_zero : exampleF3V ≠ 0 := by
  decide

/-- For $u = (1, 2, 0)$, $v = (1, 1, 2)$ in $\mathbb{F}_3^3$ and $c = 1$,
$d_H(u, 1 \cdot v) = 2$. -/
theorem hammingDist_exampleF3_one :
    hammingDist exampleF3U ((1 : ZMod 3) • exampleF3V) = 2 := by
  decide

/-- For $u = (1, 2, 0)$, $v = (1, 1, 2)$ in $\mathbb{F}_3^3$ and $c = 2$,
$d_H(u, 2 \cdot v) = 2$. -/
theorem hammingDist_exampleF3_two :
    hammingDist exampleF3U ((2 : ZMod 3) • exampleF3V) = 2 := by
  decide

/-- For $u = (1, 2, 0)$ and $v = (1, 1, 2)$ in $\mathbb{F}_3^3$,
$\mathrm{angle}_H(u, v) = 2$. -/
theorem hammingAngle_exampleF3 :
    hammingAngle exampleF3U exampleF3V = 2 := by
  rw [hammingAngle_eq_finset_inf']
  decide

/-- For $u = (1, 2, 0)$ and $v = (1, 1, 2)$ in $\mathbb{F}_3^3$,
$u \cdot v = 1 \cdot 1 + 2 \cdot 1 + 0 \cdot 2 = 0$. -/
theorem dotProduct_exampleF3 :
    dotProduct exampleF3U exampleF3V = 0 := by
  decide

/-- For $u = (1, 2, 0)$ and $v = (1, 1, 2)$ in $\mathbb{F}_3^3$,
$\mathrm{angle}_H(u, v) = 2 < 3 = |\mathrm{Fin}\ 3|$. -/
theorem hammingAngle_exampleF3_lt_card :
    hammingAngle exampleF3U exampleF3V < Fintype.card (Fin 3) := by
  rw [hammingAngle_exampleF3]
  decide

/-- Failure of the converse to `dotProduct_eq_zero_of_hammingAngle_eq_card`: there exist nonzero
vectors $u, v \in \mathbb{F}_3^3$ with $u \cdot v = 0$ and $\mathrm{angle}_H(u, v) < 3$. -/
theorem exists_dotProduct_eq_zero_and_hammingAngle_lt_card :
    ∃ u v : Fin 3 → ZMod 3,
      u ≠ 0 ∧ v ≠ 0 ∧ dotProduct u v = 0 ∧ hammingAngle u v < Fintype.card (Fin 3) :=
  ⟨exampleF3U, exampleF3V, exampleF3U_ne_zero, exampleF3V_ne_zero,
    dotProduct_exampleF3, hammingAngle_exampleF3_lt_card⟩

/-- Disproof of the weakened phrasing in Section 4.4(B) ("at every coordinate at most one of
$u_i, v_i$ is nonzero"): there exist nonzero vectors $u, v \in \mathbb{F}_3^3$ with disjoint
supports (at most one coordinate nonzero at every position) whose Hamming angle is strictly less
than $3$, due to a shared zero coordinate. -/
theorem exists_disjoint_support_hammingAngle_lt_card :
    ∃ u v : Fin 3 → ZMod 3,
      u ≠ 0 ∧ v ≠ 0 ∧
        Disjoint (Function.support u) (Function.support v) ∧
        hammingAngle u v < Fintype.card (Fin 3) := by
  refine ⟨![1, 0, 0], ![0, 1, 0], by decide, by decide, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro i hu hv
    fin_cases i <;> simp_all
  · rw [hammingAngle_eq_finset_inf']
    decide

end Papers.arxiv_2605_12216
