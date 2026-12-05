module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kamil Otal, "Angle Between Two Vectors over Finite Fields and an Application to Projective Unique
Decoding", arXiv:2605.12216 (v1), https://arxiv.org/abs/2605.12216. Original paper copyright (c)
2026 Kamil Otal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2605_12216.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# An Application of the Hamming Angle: Projective Unique Decoding

This module formalizes Section 5 (`\label{sec:application}`, lines 393–566) of Kamil Otal,
*"Angle Between Two Vectors over Finite Fields and an Application to Projective Unique Decoding"*
(`arXiv:2605.12216v1`).

Given a vector $u \in F^\iota$ and a subset $S \subseteq F^\iota$, the Hamming angle from $u$ to
$S$ is defined by minimizing $\mathrm{angle}_H(u, v)$ over all nonzero vectors $v \in S \setminus
\{0\}$ (Definition 5.1). When $C \subseteq F^\iota$ is a linear code, scalar closure of
$C \setminus \{0\}$ implies that $\mathrm{angle}_H(u, C)$ equals the minimum Hamming distance from
$u$ to a nonzero codeword of $C$, and hence satisfies
$\mathrm{angle}_H(u, C) \ge d_H(u, C)$ with equality if and only if $d_H(u, C)$ is attained at a
nonzero codeword (Proposition 5.2 and Remark 5.3).

Using the triangle inequality for $\mathrm{angle}_H$ and the minimum-weight characterization of the
minimum distance $d = d_H(C)$ of a linear code, Theorem 5.4 establishes *angular (projective)
unique decoding*: whenever $\mathrm{angle}_H(u, C) < d / 2$, the closest projective codeword
$[c^\star] \in \mathbb{P}(C)$ is uniquely determined by $u$ (and any two minimizing nonzero
codewords differ by a unit scalar in $F^\times$). Corollary 5.6 deduces that the projective
list-decoding set $L_{\mathrm{proj}}(u, \rho) = \{[c] \in \mathbb{P}(C) : \mathrm{angle}_H(u, c) <
\rho\}$ has cardinality at most $1$ for every radius $\rho < d / 2$. Finally, Section 5.3 connects
projective unique decoding to affine lines and $\delta$-correlated agreement in the proximity-gap
problem.

## Main declarations

* `Papers.arxiv_2605_12216.hammingAngleToSet`,
  `Papers.arxiv_2605_12216.hammingAngleToSet_def`,
  `Papers.arxiv_2605_12216.hammingAngleToSet_le`,
  `Papers.arxiv_2605_12216.exists_mem_ne_zero_hammingAngle_eq_hammingAngleToSet`,
  `Papers.arxiv_2605_12216.le_hammingAngleToSet_iff`,
  `Papers.arxiv_2605_12216.hammingAngleToSet_lt_iff`,
  `Papers.arxiv_2605_12216.hammingAngleToSet_units_smul_left`: Hamming angle
  $\mathrm{angle}_H(u, S) = \min_{v \in S \setminus \{0\}} \mathrm{angle}_H(u, v)$ from a vector
  to a set and its basic API.
* `Papers.arxiv_2605_12216.hammingAngleToSet_submodule_eq_sInf_hammingDist`,
  `Papers.arxiv_2605_12216.hammingAngleToSet_submodule_eq_hammingDistInf_diff_zero`,
  `Papers.arxiv_2605_12216.exists_mem_ne_zero_hammingDist_eq_hammingAngleToSet`,
  `Papers.arxiv_2605_12216.hammingDistInf_eq_min_hammingNorm_hammingAngleToSet`,
  `Papers.arxiv_2605_12216.hammingDistInf_le_hammingAngleToSet`,
  `Papers.arxiv_2605_12216.hammingAngleToSet_eq_hammingDistInf_iff`: exact relation between
  $\mathrm{angle}_H(u, C)$ and $d_H(u, C)$ for a linear subspace $C$.
* `Papers.arxiv_2605_12216.hammingAngleToSet_eq_hammingDistInf_of_exists_lt_hammingNorm`:
  equality $\mathrm{angle}_H(u, C) = d_H(u, C)$ in the proximity regime where $u$ is at least as
  close to some nonzero codeword as to $0$.
* `Papers.arxiv_2605_12216.exists_hammingDistInf_lt_hammingAngleToSet`: counterexample to the
  naive identity $\mathrm{angle}_H(u, C) = d_H(u, C)$ when $0$ is strictly closer to $u$ than any
  nonzero codeword.
* `Papers.arxiv_2605_12216.eq_of_hammingDist_lt_half_hammingMinDist`: classical unique decoding
  within radius $d / 2$.
* `Papers.arxiv_2605_12216.hammingMinDist_le_hammingAngle_of_not_exists_units_smul`,
  `Papers.arxiv_2605_12216.hammingAngleProjectiveCodeword`,
  `Papers.arxiv_2605_12216.hammingMinDist_le_hammingAngle_of_projectivization_ne`,
  `Papers.arxiv_2605_12216.exists_units_smul_of_two_mul_hammingAngle_lt_hammingMinDist`,
  `Papers.arxiv_2605_12216.exists_units_smul_of_hammingAngle_lt_half_hammingMinDist`,
  `Papers.arxiv_2605_12216.eq_of_hammingAngle_le_of_two_mul_lt_hammingMinDist`,
  `Papers.arxiv_2605_12216.ne_bot_of_hammingAngleToSet_lt_half_hammingMinDist`,
  `Papers.arxiv_2605_12216.ne_zero_of_hammingAngleToSet_lt_half_hammingMinDist`: projective
  codeword separation $\mathrm{angle}_H(c_1, c_2) \ge d$ and uniqueness within radius $d / 2$.
* `Papers.arxiv_2605_12216.angular_unique_decoding`,
  `Papers.arxiv_2605_12216.angular_unique_decoding_projectivization`: angular unique decoding in
  vector and projective forms.
* `Papers.arxiv_2605_12216.projectiveDecodingList`,
  `Papers.arxiv_2605_12216.subsingleton_projectiveDecodingList`,
  `Papers.arxiv_2605_12216.finite_projectiveDecodingList`,
  `Papers.arxiv_2605_12216.encard_projectiveDecodingList_le_one`,
  `Papers.arxiv_2605_12216.ncard_projectiveDecodingList_le_one`: list-size-at-most-one bounds for
  $L_{\mathrm{proj}}(u, \rho)$ when $\rho < d / 2$.
* `Papers.arxiv_2605_12216.affineLine`, `Papers.arxiv_2605_12216.HasCorrelatedAgreement`,
  `Papers.arxiv_2605_12216.HasCorrelatedAgreement.exists_mem_hammingDist_combination_le`,
  `Papers.arxiv_2605_12216.HasCorrelatedAgreement.exists_mem_hammingDist_affineLine_le`: affine
  lines $L_{f, g}$ and the $2$-dimensional linear combination property of $\delta$-correlated
  agreement.
* `Papers.arxiv_2605_12216.ternary_repetition_angular_decoding_benchmark`: concrete non-binary
  verification on the ternary repetition code of length $3$ over $\mathbb{F}_3$.

## Source correspondence

* Definition 5.1 (`\label{def:angle-to-set}`, `Angle.tex`, lines 404–408):
  `hammingAngleToSet`, `hammingAngleToSet_def`, `hammingAngleToSet_le`,
  `exists_mem_ne_zero_hammingAngle_eq_hammingAngleToSet`, `le_hammingAngleToSet_iff`,
  `hammingAngleToSet_lt_iff`, `hammingAngleToSet_units_smul_left`.
* Section 5.1 caution (`Angle.tex`, lines 412–414): `exists_hammingDistInf_lt_hammingAngleToSet`.
* Proposition 5.2 (`\label{prop:angle-vs-dist}`, `Angle.tex`, lines 416–438):
  `hammingAngleToSet_submodule_eq_sInf_hammingDist`,
  `hammingAngleToSet_submodule_eq_hammingDistInf_diff_zero`,
  `exists_mem_ne_zero_hammingDist_eq_hammingAngleToSet`,
  `hammingDistInf_eq_min_hammingNorm_hammingAngleToSet`,
  `hammingDistInf_le_hammingAngleToSet`, `hammingAngleToSet_eq_hammingDistInf_iff`.
* Remark 5.3 (`\label{rem:proximity-regime}`, `Angle.tex`, lines 440–448):
  `hammingAngleToSet_eq_hammingDistInf_of_exists_lt_hammingNorm`.
* Classical unique decoding (`Angle.tex`, lines 457–459):
  `eq_of_hammingDist_lt_half_hammingMinDist`.
* Theorem 5.4 (`\label{thm:angular-unique-decoding}`, `Angle.tex`, lines 463–492):
  `hammingMinDist_le_hammingAngle_of_not_exists_units_smul`,
  `hammingAngleProjectiveCodeword`, `hammingMinDist_le_hammingAngle_of_projectivization_ne`,
  `exists_units_smul_of_two_mul_hammingAngle_lt_hammingMinDist`,
  `exists_units_smul_of_hammingAngle_lt_half_hammingMinDist`,
  `ne_bot_of_hammingAngleToSet_lt_half_hammingMinDist`,
  `ne_zero_of_hammingAngleToSet_lt_half_hammingMinDist`,
  `angular_unique_decoding`, `angular_unique_decoding_projectivization`,
  `ternary_repetition_angular_decoding_benchmark`.
* Corollary 5.6 (`\label{cor:list-size-one}`, `Angle.tex`, lines 506–512):
  `projectiveDecodingList`, `subsingleton_projectiveDecodingList`,
  `finite_projectiveDecodingList`, `encard_projectiveDecodingList_le_one`,
  `ncard_projectiveDecodingList_le_one`.
* Section 5.3 (`\label{ssec:relation-proximity}`, `Angle.tex`, lines 514–565):
  `eq_of_hammingAngle_le_of_two_mul_lt_hammingMinDist`, `affineLine`, `HasCorrelatedAgreement`,
  `HasCorrelatedAgreement.exists_mem_hammingDist_combination_le`,
  `HasCorrelatedAgreement.exists_mem_hammingDist_affineLine_le`.
-/

public section

namespace Papers.arxiv_2605_12216

private lemma diff_zero_nonempty_of_ne_bot {ι F : Type*} [Field F] {C : Submodule F (ι → F)}
    (hC : C ≠ ⊥) :
    ((C : Set (ι → F)) \ {0}).Nonempty := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact ⟨c, hc, hc0⟩

/-! ### Section 5.1: The Hamming angle to a set (`\label{ssec:angle-to-set}`) -/

section AngleToSet

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The **Hamming angle from a vector $u$ to a set $S$** is the minimum Hamming angle between $u$
and a nonzero element of $S$:
$$\mathrm{angle}_H(u, S) := \min_{v \in S \setminus \{0\}} \mathrm{angle}_H(u, v).$$
When $S \setminus \{0\} = \emptyset$, this evaluates to $\inf \emptyset = 0$ in $\mathbb{N}$. -/
noncomputable def hammingAngleToSet (u : ι → F) (S : Set (ι → F)) : ℕ :=
  sInf (hammingAngle u '' (S \ {0}))

/-- Unfolding lemma for `hammingAngleToSet`. -/
theorem hammingAngleToSet_def (u : ι → F) (S : Set (ι → F)) :
    hammingAngleToSet u S = sInf (hammingAngle u '' (S \ {0})) := by
  rfl

/-- For every nonzero element $v \in S$, the set angle $\mathrm{angle}_H(u, S)$ is bounded above
by $\mathrm{angle}_H(u, v)$. -/
theorem hammingAngleToSet_le {u v : ι → F} {S : Set (ι → F)} (hvS : v ∈ S) (hv0 : v ≠ 0) :
    hammingAngleToSet u S ≤ hammingAngle u v :=
  Nat.sInf_le ⟨v, ⟨hvS, hv0⟩, rfl⟩

/-- When $S$ contains at least one nonzero vector, the minimum defining $\mathrm{angle}_H(u, S)$
is attained at some nonzero $v \in S$. -/
theorem exists_mem_ne_zero_hammingAngle_eq_hammingAngleToSet (u : ι → F) {S : Set (ι → F)}
    (hS : (S \ {0}).Nonempty) :
    ∃ v ∈ S, v ≠ 0 ∧ hammingAngle u v = hammingAngleToSet u S := by
  obtain ⟨v, ⟨hvS, hv0⟩, hveq⟩ := Nat.sInf_mem (hS.image (hammingAngle u))
  exact ⟨v, hvS, hv0, hveq⟩

/-- Lower bound characterization of `hammingAngleToSet` when $S \setminus \{0\}$ is nonempty:
$k \le \mathrm{angle}_H(u, S)$ if and only if $k \le \mathrm{angle}_H(u, v)$ for all nonzero
$v \in S$. -/
theorem le_hammingAngleToSet_iff {u : ι → F} {S : Set (ι → F)} (hS : (S \ {0}).Nonempty) {k : ℕ} :
    k ≤ hammingAngleToSet u S ↔ ∀ v ∈ S, v ≠ 0 → k ≤ hammingAngle u v := by
  refine ⟨fun hk v hvS hv0 ↦ hk.trans (hammingAngleToSet_le hvS hv0), fun hk ↦ ?_⟩
  obtain ⟨v, hvS, hv0, hveq⟩ := exists_mem_ne_zero_hammingAngle_eq_hammingAngleToSet u hS
  exact hveq ▸ hk v hvS hv0

/-- Strict upper bound characterization of `hammingAngleToSet` when $S \setminus \{0\}$ is
nonempty: $\mathrm{angle}_H(u, S) < k$ if and only if there exists a nonzero $v \in S$ with
$\mathrm{angle}_H(u, v) < k$. -/
theorem hammingAngleToSet_lt_iff {u : ι → F} {S : Set (ι → F)} (hS : (S \ {0}).Nonempty) {k : ℕ} :
    hammingAngleToSet u S < k ↔ ∃ v ∈ S, v ≠ 0 ∧ hammingAngle u v < k := by
  refine ⟨fun hk ↦ ?_, fun ⟨v, hvS, hv0, hlt⟩ ↦ (hammingAngleToSet_le hvS hv0).trans_lt hlt⟩
  obtain ⟨v, hvS, hv0, hveq⟩ := exists_mem_ne_zero_hammingAngle_eq_hammingAngleToSet u hS
  exact ⟨v, hvS, hv0, hveq.trans_lt hk⟩

/-- Rescaling the query vector $u$ by a unit scalar leaves $\mathrm{angle}_H(u, S)$ unchanged. -/
@[simp, grind =]
theorem hammingAngleToSet_units_smul_left (α : Fˣ) (u : ι → F) (S : Set (ι → F)) :
    hammingAngleToSet ((α : F) • u) S = hammingAngleToSet u S := by
  rw [hammingAngleToSet_def, hammingAngleToSet_def]
  congr 1
  ext d
  simp [hammingAngle_units_smul_left]

/-! ### Angle vs. distance to a linear subspace -/

/-- For any linear subspace $C \subseteq F^\iota$, minimizing $\mathrm{angle}_H(u, c)$ over
$c \in C \setminus \{0\}$ coincides with minimizing the Hamming distance $d_H(u, c)$ over
$c \in C \setminus \{0\}$. -/
theorem hammingAngleToSet_submodule_eq_sInf_hammingDist (u : ι → F) (C : Submodule F (ι → F)) :
    hammingAngleToSet u (C : Set (ι → F)) =
      sInf (hammingDist u '' ((C : Set (ι → F)) \ {0})) := by
  rcases ((C : Set (ι → F)) \ {0}).eq_empty_or_nonempty with hempty | hne
  · simp [hammingAngleToSet_def, hempty]
  · apply le_antisymm
    · obtain ⟨w, ⟨hwC, hw0⟩, hweq⟩ := Nat.sInf_mem (hne.image (hammingDist u))
      rw [← hweq]
      exact (hammingAngleToSet_le hwC hw0).trans (hammingAngle_le_hammingDist u w)
    · obtain ⟨v, hvC, hv0, hveq⟩ := exists_mem_ne_zero_hammingAngle_eq_hammingAngleToSet u hne
      obtain ⟨c, hceq⟩ := exists_units_smul_hammingDist_eq_hammingAngle u v
      rw [← hveq, ← hceq]
      have hcvC : (c : F) • v ∈ (C : Set (ι → F)) := C.smul_mem (c : F) hvC
      have hcv0 : (c : F) • v ≠ 0 := smul_ne_zero (Units.ne_zero c) hv0
      exact Nat.sInf_le ⟨(c : F) • v, ⟨hcvC, hcv0⟩, rfl⟩

/-- Reformulation in terms of `TauCeti.hammingDistInf`: for any linear subspace
$C \subseteq F^\iota$, $\mathrm{angle}_H(u, C) = d_H(u, C \setminus \{0\})$. -/
theorem hammingAngleToSet_submodule_eq_hammingDistInf_diff_zero (u : ι → F)
    (C : Submodule F (ι → F)) :
    hammingAngleToSet u (C : Set (ι → F)) =
      TauCeti.hammingDistInf u ((C : Set (ι → F)) \ {0}) := by
  rw [hammingAngleToSet_submodule_eq_sInf_hammingDist, TauCeti.hammingDistInf_def]

/-- For a nonzero linear subspace $C \neq \{0\}$, the set angle $\mathrm{angle}_H(u, C)$ is
attained as the Hamming distance $d_H(u, c)$ to some nonzero codeword $c \in C \setminus \{0\}$. -/
theorem exists_mem_ne_zero_hammingDist_eq_hammingAngleToSet (u : ι → F) {C : Submodule F (ι → F)}
    (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingDist u c = hammingAngleToSet u (C : Set (ι → F)) := by
  rw [hammingAngleToSet_submodule_eq_hammingDistInf_diff_zero]
  obtain ⟨c, ⟨hcC, hc0⟩, hdist⟩ :=
    TauCeti.exists_mem_hammingDist_eq_hammingDistInf u (diff_zero_nonempty_of_ne_bot hC)
  exact ⟨c, hcC, hc0, hdist⟩

/-- For a nonzero linear subspace $C \neq \{0\}$, the Hamming distance from $u$ to $C$ splits as
$$d_H(u, C) = \min\bigl(\mathrm{wt}_H(u),\, \mathrm{angle}_H(u, C)\bigr).$$ -/
theorem hammingDistInf_eq_min_hammingNorm_hammingAngleToSet (u : ι → F) {C : Submodule F (ι → F)}
    (hC : C ≠ ⊥) :
    TauCeti.hammingDistInf u (C : Set (ι → F)) =
      min (hammingNorm u) (hammingAngleToSet u (C : Set (ι → F))) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa [hammingDist_zero_right] using TauCeti.hammingDistInf_le (y := u) C.zero_mem
    · obtain ⟨c, hcC, -, hdist⟩ := exists_mem_ne_zero_hammingDist_eq_hammingAngleToSet u hC
      rw [← hdist]
      exact TauCeti.hammingDistInf_le hcC
  · obtain ⟨c, hcC, hdist⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf u ⟨0, C.zero_mem⟩
    rw [← hdist]
    by_cases hc0 : c = 0
    · subst hc0
      rw [hammingDist_zero_right]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans
        ((hammingAngleToSet_le hcC hc0).trans (hammingAngle_le_hammingDist u c))

/-- For any nonzero linear subspace $C \neq \{0\}$, $d_H(u, C) \le \mathrm{angle}_H(u, C)$. -/
theorem hammingDistInf_le_hammingAngleToSet (u : ι → F) {C : Submodule F (ι → F)} (hC : C ≠ ⊥) :
    TauCeti.hammingDistInf u (C : Set (ι → F)) ≤ hammingAngleToSet u (C : Set (ι → F)) := by
  rw [hammingDistInf_eq_min_hammingNorm_hammingAngleToSet u hC]
  exact min_le_right _ _

/-- For a nonzero linear subspace $C \neq \{0\}$, $\mathrm{angle}_H(u, C) = d_H(u, C)$ if and only
if $d_H(u, C)$ is attained at some nonzero codeword $c \in C \setminus \{0\}$. -/
theorem hammingAngleToSet_eq_hammingDistInf_iff (u : ι → F) {C : Submodule F (ι → F)}
    (hC : C ≠ ⊥) :
    hammingAngleToSet u (C : Set (ι → F)) = TauCeti.hammingDistInf u (C : Set (ι → F)) ↔
      ∃ c ∈ C, c ≠ 0 ∧ hammingDist u c = TauCeti.hammingDistInf u (C : Set (ι → F)) := by
  constructor
  · intro heq
    rw [← heq]
    exact exists_mem_ne_zero_hammingDist_eq_hammingAngleToSet u hC
  · rintro ⟨c, hcC, hc0, hdist⟩
    refine le_antisymm ?_ (hammingDistInf_le_hammingAngleToSet u hC)
    rw [← hdist]
    exact (hammingAngleToSet_le hcC hc0).trans (hammingAngle_le_hammingDist u c)

/-- Whenever $u$ is at least as close to some nonzero codeword $c \in C \setminus \{0\}$ as it is
to $0$ ($d_H(u, c) \le \mathrm{wt}_H(u)$), the Hamming angle to $C$ and the Hamming distance to
$C$ coincide: $\mathrm{angle}_H(u, C) = d_H(u, C)$. -/
theorem hammingAngleToSet_eq_hammingDistInf_of_exists_lt_hammingNorm {u : ι → F}
    {C : Submodule F (ι → F)} (h : ∃ c ∈ C, c ≠ 0 ∧ hammingDist u c ≤ hammingNorm u) :
    hammingAngleToSet u (C : Set (ι → F)) = TauCeti.hammingDistInf u (C : Set (ι → F)) := by
  rcases h with ⟨c, hcC, hc0, hle⟩
  have hC : C ≠ ⊥ := fun hbot ↦ hc0 ((Submodule.mem_bot F).mp (hbot ▸ hcC))
  rw [hammingDistInf_eq_min_hammingNorm_hammingAngleToSet u hC, eq_comm, min_eq_right_iff]
  exact ((hammingAngleToSet_le hcC hc0).trans (hammingAngle_le_hammingDist u c)).trans hle

end AngleToSet

/-- Counterexample showing that $\mathrm{angle}_H(u, C) = d_H(u, C)$ fails in general: for the
ternary repetition code $C \subseteq \mathbb{F}_3^3$ and the nonzero vector
$u = (1, 0, 0) \in \mathbb{F}_3^3 \setminus \{0\}$, the zero vector is strictly closer to $u$ than
any nonzero codeword, yielding $d_H(u, C) = 1 < 2 = \mathrm{angle}_H(u, C)$. -/
theorem exists_hammingDistInf_lt_hammingAngleToSet :
    ∃ (C : Submodule (ZMod 3) (Fin 3 → ZMod 3)) (u : Fin 3 → ZMod 3),
      C ≠ ⊥ ∧ u ≠ 0 ∧
        TauCeti.hammingDistInf u (C : Set (Fin 3 → ZMod 3)) <
          hammingAngleToSet u (C : Set (Fin 3 → ZMod 3)) := by
  let C := TauCeti.repetitionCode (ZMod 3) (Fin 3)
  let u : Fin 3 → ZMod 3 := ![1, 0, 0]
  have hc₁ : Function.const (Fin 3) (1 : ZMod 3) ∈ C :=
    (TauCeti.mem_repetitionCode (ZMod 3) (Fin 3)).mpr ⟨1, rfl⟩
  have hc₁0 : Function.const (Fin 3) (1 : ZMod 3) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    revert h0
    decide
  have hC : C ≠ ⊥ := fun hbot ↦ hc₁0 ((Submodule.mem_bot (ZMod 3)).mp (hbot ▸ hc₁))
  have hu : u ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    revert h0
    decide
  have hdist_le : TauCeti.hammingDistInf u (C : Set (Fin 3 → ZMod 3)) ≤ 1 := by
    have h0 : hammingDist u 0 = 1 := by decide
    exact (TauCeti.hammingDistInf_le C.zero_mem).trans_eq h0
  have hang_ge : 2 ≤ hammingAngleToSet u (C : Set (Fin 3 → ZMod 3)) := by
    obtain ⟨c, hcC, hc0, hdist⟩ := exists_mem_ne_zero_hammingDist_eq_hammingAngleToSet u hC
    rw [← hdist]
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode (ZMod 3) (Fin 3)).mp hcC
    have ha : a ≠ 0 := fun ha0 ↦ hc0 (by subst ha0; rfl)
    have hdec : ∀ b : ZMod 3, b ≠ 0 → 2 ≤ hammingDist u (Function.const (Fin 3) b) := by decide
    exact hdec a ha
  exact ⟨C, u, hC, hu, Nat.lt_of_le_of_lt hdist_le hang_ge⟩

/-! ### Section 5.2: Angular unique decoding (`\label{ssec:angular-decoding}`) -/

section AngularUniqueDecoding

variable {ι F : Type*} [Fintype ι] [DecidableEq F]

/-- Classical unique decoding within radius $d / 2$: for any code $C \subseteq F^\iota$ of
minimum distance $d = d_H(C)$ and any received word $u \in F^\iota$, there is at most one codeword
$c \in C$ satisfying $d_H(u, c) < d / 2$. -/
theorem eq_of_hammingDist_lt_half_hammingMinDist {C : Set (ι → F)} {u c₁ c₂ : ι → F}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : (hammingDist u c₁ : ℝ) < (Set.hammingMinDist C : ℝ) / 2)
    (h₂ : (hammingDist u c₂ : ℝ) < (Set.hammingMinDist C : ℝ) / 2) :
    c₁ = c₂ := by
  by_contra hne
  have hle : (Set.hammingMinDist C : ℝ) ≤ (hammingDist c₁ c₂ : ℝ) := by
    exact_mod_cast Set.hammingMinDist_le hc₁ hc₂ hne
  have htri : (hammingDist c₁ c₂ : ℝ) ≤ (hammingDist u c₁ : ℝ) + (hammingDist u c₂ : ℝ) := by
    have h := hammingDist_triangle c₁ u c₂
    rw [hammingDist_comm c₁ u] at h
    exact_mod_cast h
  linarith

variable [Field F]

/-- Projective codeword separation: if two codewords $c_1, c_2 \in C$ of a linear code $C$ do not
lie on the same projective ray ($c_1 \notin F^\times \cdot c_2$), then for every
$\alpha \in F^\times$ the difference $c_1 - \alpha c_2$ is a nonzero codeword of weight at least
$d_H(C)$, so $\mathrm{angle}_H(c_1, c_2) \ge d_H(C)$. -/
theorem hammingMinDist_le_hammingAngle_of_not_exists_units_smul {C : Submodule F (ι → F)}
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hrel : ¬ ∃ α : Fˣ, c₁ = (α : F) • c₂) :
    Set.hammingMinDist (C : Set (ι → F)) ≤ hammingAngle c₁ c₂ := by
  rw [le_hammingAngle_iff]
  intro α
  have hmem : c₁ - (α : F) • c₂ ∈ C := C.sub_mem hc₁ (C.smul_mem (α : F) hc₂)
  have hne : c₁ - (α : F) • c₂ ≠ 0 := fun h0 ↦ hrel ⟨α, sub_eq_zero.mp h0⟩
  rw [TauCeti.hammingDist_eq_hammingNorm_sub]
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hmem hne

/-- The Hamming angle $\mathrm{angle}_H(u, [c])$ between an ambient vector $u \in F^\iota$ and a
projective codeword $p = [c] \in \mathbb{P}(C)$. -/
noncomputable def hammingAngleProjectiveCodeword {C : Submodule F (ι → F)} (u : ι → F)
    (p : Projectivization F C) : ℕ :=
  hammingAngle u (p.rep : ι → F)

/-- Unfolding lemma for `hammingAngleProjectiveCodeword`. -/
theorem hammingAngleProjectiveCodeword_def {C : Submodule F (ι → F)} (u : ι → F)
    (p : Projectivization F C) :
    hammingAngleProjectiveCodeword u p = hammingAngle u (p.rep : ι → F) := by
  rfl

/-- Evaluating `hammingAngleProjectiveCodeword` on `Projectivization.mk F c hc` gives
$\mathrm{angle}_H(u, c)$, independent of the chosen representative of $[c] \in \mathbb{P}(C)$. -/
@[simp, grind =]
theorem hammingAngleProjectiveCodeword_mk {C : Submodule F (ι → F)} (u : ι → F) (c : C)
    (hc : c ≠ 0) :
    hammingAngleProjectiveCodeword u (Projectivization.mk F c hc) =
      hammingAngle u (c : ι → F) := by
  rw [hammingAngleProjectiveCodeword_def]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F c hc
  have hval : (((Projectivization.mk F c hc).rep : C) : ι → F) = (a : F) • (c : ι → F) := by
    rw [← ha]
    rfl
  rw [hval, hammingAngle_units_smul_right]

/-- Distinct projective codewords $p_1 \neq p_2$ in $\mathbb{P}(C)$ have Hamming angle at least the
minimum distance $d_H(C)$. -/
theorem hammingMinDist_le_hammingAngle_of_projectivization_ne {C : Submodule F (ι → F)}
    {p₁ p₂ : Projectivization F C} (hne : p₁ ≠ p₂) :
    Set.hammingMinDist (C : Set (ι → F)) ≤
      hammingAngle (p₁.rep : ι → F) (p₂.rep : ι → F) := by
  refine hammingMinDist_le_hammingAngle_of_not_exists_units_smul p₁.rep.2 p₂.rep.2 ?_
  rintro ⟨α, hα⟩
  apply hne
  rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff]
  exact ⟨α, Subtype.ext hα.symm⟩

/-- Pairwise angular uniqueness within radius $d / 2$ in integer form: if two codewords
$c_1, c_2 \in C$ both satisfy $2\,\mathrm{angle}_H(u, c_i) < d_H(C)$, then $c_1$ and $c_2$ are
nonzero scalar multiples of each other. -/
theorem exists_units_smul_of_two_mul_hammingAngle_lt_hammingMinDist {C : Submodule F (ι → F)}
    {u c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : 2 * hammingAngle u c₁ < Set.hammingMinDist (C : Set (ι → F)))
    (h₂ : 2 * hammingAngle u c₂ < Set.hammingMinDist (C : Set (ι → F))) :
    ∃ α : Fˣ, c₁ = (α : F) • c₂ := by
  by_contra hrel
  have hle := hammingMinDist_le_hammingAngle_of_not_exists_units_smul hc₁ hc₂ hrel
  have htri : hammingAngle c₁ c₂ ≤ hammingAngle u c₁ + hammingAngle u c₂ := by
    rw [hammingAngle_comm u c₁]
    exact hammingAngle_triangle c₁ u c₂
  omega

/-- Pairwise angular uniqueness within radius $d / 2$ in real-division form: if two codewords
$c_1, c_2 \in C$ both satisfy $\mathrm{angle}_H(u, c_i) < d_H(C) / 2$, then $c_1 = \alpha c_2$ for
some $\alpha \in F^\times$. -/
theorem exists_units_smul_of_hammingAngle_lt_half_hammingMinDist {C : Submodule F (ι → F)}
    {u c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : (hammingAngle u c₁ : ℝ) < (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2)
    (h₂ : (hammingAngle u c₂ : ℝ) < (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    ∃ α : Fˣ, c₁ = (α : F) • c₂ := by
  by_contra hrel
  have hle : (Set.hammingMinDist (C : Set (ι → F)) : ℝ) ≤ (hammingAngle c₁ c₂ : ℝ) := by
    exact_mod_cast hammingMinDist_le_hammingAngle_of_not_exists_units_smul hc₁ hc₂ hrel
  have htri : (hammingAngle c₁ c₂ : ℝ) ≤ (hammingAngle u c₁ : ℝ) + (hammingAngle u c₂ : ℝ) := by
    have h := hammingAngle_triangle c₁ u c₂
    rw [hammingAngle_comm c₁ u] at h
    exact_mod_cast h
  linarith

/-- Uniqueness obstruction for closed angular balls: whenever $2\rho < d_H(C)$, no two distinct
projective codewords $p_1, p_2 \in \mathbb{P}(C)$ can both satisfy
$\mathrm{angle}_H(u, p_i) \le \rho$. -/
theorem eq_of_hammingAngle_le_of_two_mul_lt_hammingMinDist {C : Submodule F (ι → F)}
    {u : ι → F} {ρ : ℝ} {p₁ p₂ : Projectivization F C}
    (hρ : 2 * ρ < (Set.hammingMinDist (C : Set (ι → F)) : ℝ))
    (h₁ : (hammingAngleProjectiveCodeword u p₁ : ℝ) ≤ ρ)
    (h₂ : (hammingAngleProjectiveCodeword u p₂ : ℝ) ≤ ρ) :
    p₁ = p₂ := by
  by_contra hne
  have hle : (Set.hammingMinDist (C : Set (ι → F)) : ℝ) ≤
      (hammingAngle (p₁.rep : ι → F) (p₂.rep : ι → F) : ℝ) := by
    exact_mod_cast hammingMinDist_le_hammingAngle_of_projectivization_ne hne
  have htri : (hammingAngle (p₁.rep : ι → F) (p₂.rep : ι → F) : ℝ) ≤
      (hammingAngleProjectiveCodeword u p₁ : ℝ) + (hammingAngleProjectiveCodeword u p₂ : ℝ) := by
    rw [hammingAngleProjectiveCodeword_def, hammingAngleProjectiveCodeword_def]
    have h := hammingAngle_triangle (p₁.rep : ι → F) u (p₂.rep : ι → F)
    rw [hammingAngle_comm (p₁.rep : ι → F) u] at h
    exact_mod_cast h
  linarith

/-- A strict angular decoding bound $\mathrm{angle}_H(u, C) < d_H(C) / 2$ implies that the minimum
distance $d_H(C)$ is strictly positive, so the linear code $C$ is nonzero ($C \neq \perp$). -/
theorem ne_bot_of_hammingAngleToSet_lt_half_hammingMinDist {C : Submodule F (ι → F)} {u : ι → F}
    (h : (hammingAngleToSet u (C : Set (ι → F)) : ℝ) <
      (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    C ≠ ⊥ := by
  intro hbot
  subst hbot
  have hzero : Set.hammingMinDist ((⊥ : Submodule F (ι → F)) : Set (ι → F)) = 0 := by
    rw [Submodule.bot_coe, Set.hammingMinDist_singleton]
  rw [hzero] at h
  have hnonneg : (0 : ℝ) ≤ (hammingAngleToSet u ((⊥ : Submodule F (ι → F)) : Set (ι → F)) : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- A strict angular decoding bound $\mathrm{angle}_H(u, C) < d_H(C) / 2$ automatically implies
that $u \neq 0$ (since $\mathrm{angle}_H(0, C) \ge d_H(C)$ for any nonzero linear code $C$). -/
theorem ne_zero_of_hammingAngleToSet_lt_half_hammingMinDist {C : Submodule F (ι → F)} {u : ι → F}
    (h : (hammingAngleToSet u (C : Set (ι → F)) : ℝ) <
      (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    u ≠ 0 := by
  intro hu
  subst hu
  have hC : C ≠ ⊥ := ne_bot_of_hammingAngleToSet_lt_half_hammingMinDist h
  have hS : ((C : Set (ι → F)) \ {0}).Nonempty := diff_zero_nonempty_of_ne_bot hC
  have hge : Set.hammingMinDist (C : Set (ι → F)) ≤ hammingAngleToSet 0 (C : Set (ι → F)) := by
    rw [le_hammingAngleToSet_iff hS]
    intro v hvC hv0
    rw [hammingAngle_zero_left]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hvC hv0
  have hgeR : (Set.hammingMinDist (C : Set (ι → F)) : ℝ) ≤
      (hammingAngleToSet 0 (C : Set (ι → F)) : ℝ) := by
    exact_mod_cast hge
  have hnonneg : (0 : ℝ) ≤ (hammingAngleToSet 0 (C : Set (ι → F)) : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Angular unique decoding** (vector form): let $C \subseteq F^\iota$ be a linear code of
minimum distance $d = d_H(C)$ and let $u \in F^\iota$. If $\mathrm{angle}_H(u, C) < d / 2$ (which
automatically forces $u \neq 0$ and $C \neq \{0\}$), then the minimum
$\mathrm{angle}_H(u, C) = \min_{c \in C \setminus \{0\}} \mathrm{angle}_H(u, c)$ is attained at a
nonzero codeword $c^\star \in C \setminus \{0\}$ that is unique up to multiplication by an element
of $F^\times$. -/
theorem angular_unique_decoding {C : Submodule F (ι → F)} {u : ι → F}
    (h : (hammingAngleToSet u (C : Set (ι → F)) : ℝ) <
      (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    ∃ cstar ∈ C, cstar ≠ 0 ∧
      hammingAngle u cstar = hammingAngleToSet u (C : Set (ι → F)) ∧
      ∀ c ∈ C, c ≠ 0 → hammingAngle u c = hammingAngleToSet u (C : Set (ι → F)) →
        ∃ α : Fˣ, c = (α : F) • cstar := by
  have hC : C ≠ ⊥ := ne_bot_of_hammingAngleToSet_lt_half_hammingMinDist h
  have hS : ((C : Set (ι → F)) \ {0}).Nonempty := diff_zero_nonempty_of_ne_bot hC
  obtain ⟨cstar, hcstarC, hcstar0, hcstar_eq⟩ :=
    exists_mem_ne_zero_hammingAngle_eq_hammingAngleToSet u hS
  refine ⟨cstar, hcstarC, hcstar0, hcstar_eq, fun c hcC _ hc_eq ↦ ?_⟩
  exact exists_units_smul_of_hammingAngle_lt_half_hammingMinDist hcC hcstarC
    (hc_eq.symm ▸ h) (hcstar_eq.symm ▸ h)

/-- **Angular unique decoding** (projective form): if $u \in F^\iota$ satisfies
$\mathrm{angle}_H(u, C) < d_H(C) / 2$, then there exists a unique projective codeword
$p = [c^\star] \in \mathbb{P}(C)$ attaining
$\mathrm{angle}_H(u, p) = \mathrm{angle}_H(u, C)$. -/
theorem angular_unique_decoding_projectivization {C : Submodule F (ι → F)} {u : ι → F}
    (h : (hammingAngleToSet u (C : Set (ι → F)) : ℝ) <
      (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    ∃! p : Projectivization F C,
      hammingAngleProjectiveCodeword u p = hammingAngleToSet u (C : Set (ι → F)) := by
  obtain ⟨cstar, hcstarC, hcstar0, hcstar_eq, huniq⟩ := angular_unique_decoding h
  let cstar_sub : C := ⟨cstar, hcstarC⟩
  have hcstar_sub0 : cstar_sub ≠ 0 := fun h0 ↦ hcstar0 (congrArg Subtype.val h0)
  refine ⟨Projectivization.mk F cstar_sub hcstar_sub0, ?_, fun p hp ↦ ?_⟩
  · simpa [cstar_sub] using hcstar_eq
  · have hrep0 : (p.rep : ι → F) ≠ 0 := fun h0 ↦ p.rep_ne_zero (Subtype.ext h0)
    obtain ⟨α, hα⟩ := huniq (p.rep : ι → F) p.rep.2 hrep0 hp
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨α, Subtype.ext hα.symm⟩

/-! ### Projective list-decoding list size at most 1 -/

/-- The **projective list-decoding list**:
$$L_{\mathrm{proj}}(u, \rho) :=
  \bigl\{[c] \in \mathbb{P}(C) : \mathrm{angle}_H(u, c) < \rho\bigr\}.$$ -/
def projectiveDecodingList (C : Submodule F (ι → F)) (u : ι → F) (ρ : ℝ) :
    Set (Projectivization F C) :=
  {p : Projectivization F C | (hammingAngleProjectiveCodeword u p : ℝ) < ρ}

/-- Unfolding lemma for `projectiveDecodingList`. -/
theorem projectiveDecodingList_def (C : Submodule F (ι → F)) (u : ι → F) (ρ : ℝ) :
    projectiveDecodingList C u ρ =
      {p : Projectivization F C | (hammingAngleProjectiveCodeword u p : ℝ) < ρ} := by
  rfl

/-- Membership characterization for `projectiveDecodingList`. -/
@[simp, grind =]
theorem mem_projectiveDecodingList {C : Submodule F (ι → F)} {u : ι → F} {ρ : ℝ}
    {p : Projectivization F C} :
    p ∈ projectiveDecodingList C u ρ ↔ (hammingAngleProjectiveCodeword u p : ℝ) < ρ := by
  rfl

/-- For any radius $\rho \le d_H(C) / 2$, the projective list-decoding set
$L_{\mathrm{proj}}(u, \rho)$ contains at most one projective codeword (`Set.Subsingleton`). -/
theorem subsingleton_projectiveDecodingList (C : Submodule F (ι → F)) (u : ι → F) {ρ : ℝ}
    (hρ : ρ ≤ (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    (projectiveDecodingList C u ρ).Subsingleton := by
  intro p₁ hp₁ p₂ hp₂
  rw [mem_projectiveDecodingList, hammingAngleProjectiveCodeword_def] at hp₁ hp₂
  by_contra hne
  have hle : (Set.hammingMinDist (C : Set (ι → F)) : ℝ) ≤
      (hammingAngle (p₁.rep : ι → F) (p₂.rep : ι → F) : ℝ) := by
    exact_mod_cast hammingMinDist_le_hammingAngle_of_projectivization_ne hne
  have htri : (hammingAngle (p₁.rep : ι → F) (p₂.rep : ι → F) : ℝ) ≤
      (hammingAngle u (p₁.rep : ι → F) : ℝ) + (hammingAngle u (p₂.rep : ι → F) : ℝ) := by
    have h := hammingAngle_triangle (p₁.rep : ι → F) u (p₂.rep : ι → F)
    rw [hammingAngle_comm (p₁.rep : ι → F) u] at h
    exact_mod_cast h
  linarith

/-- For any radius $\rho \le d_H(C) / 2$, the projective list-decoding list
$L_{\mathrm{proj}}(u, \rho)$ is finite. -/
theorem finite_projectiveDecodingList (C : Submodule F (ι → F)) (u : ι → F) {ρ : ℝ}
    (hρ : ρ ≤ (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    (projectiveDecodingList C u ρ).Finite :=
  (subsingleton_projectiveDecodingList C u hρ).finite

/-- For any radius $\rho < d_H(C) / 2$, the projective list-decoding list
$L_{\mathrm{proj}}(u, \rho)$ has extended cardinality at most $1$. -/
theorem encard_projectiveDecodingList_le_one (C : Submodule F (ι → F)) (u : ι → F) {ρ : ℝ}
    (hρ : ρ < (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    (projectiveDecodingList C u ρ).encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.mpr (subsingleton_projectiveDecodingList C u hρ.le)

/-- For any radius $\rho < d_H(C) / 2$, the projective list-decoding list
$L_{\mathrm{proj}}(u, \rho)$ has size at most $1$. -/
theorem ncard_projectiveDecodingList_le_one (C : Submodule F (ι → F)) (u : ι → F) {ρ : ℝ}
    (hρ : ρ < (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    (projectiveDecodingList C u ρ).ncard ≤ 1 := by
  rcases (subsingleton_projectiveDecodingList C u hρ.le).eq_empty_or_singleton with heq | ⟨p, heq⟩
  · simp [heq]
  · simp [heq]

end AngularUniqueDecoding

/-! ### Section 5.3: Relation to the proximity-gap problem (`\label{ssec:relation-proximity}`) -/

section ProximityGap

variable {ι F : Type*} [Field F]

/-- The **affine line** $L_{f, g} := \{f + z g : z \in F\} \subseteq F^\iota$ through $f$ in
direction $g$. -/
def affineLine (f g : ι → F) : Set (ι → F) :=
  Set.range fun z : F ↦ f + z • g

/-- Unfolding lemma for `affineLine`. -/
theorem affineLine_def (f g : ι → F) :
    affineLine f g = Set.range fun z : F ↦ f + z • g := by
  rfl

/-- Membership characterization for `affineLine`: $w \in L_{f, g}$ if and only if $w = f + z g$
for some scalar $z \in F$. -/
@[simp, grind =]
theorem mem_affineLine {f g w : ι → F} :
    w ∈ affineLine f g ↔ ∃ z : F, f + z • g = w := by
  rfl

variable [Fintype ι]

/-- **$\delta$-correlated agreement**: a pair of vectors $(u_0, u_1)$ has $\delta$-correlated
agreement with a code $C \subseteq F^\iota$ if there exist codewords $c_0, c_1 \in C$ and a
coordinate subset $T \subseteq \iota$ of cardinality $|T| \ge (1 - \delta)|\iota|$ on which $u_0$
agrees with $c_0$ and $u_1$ agrees with $c_1$. -/
def HasCorrelatedAgreement (C : Submodule F (ι → F)) (u₀ u₁ : ι → F) (δ : ℝ) : Prop :=
  ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∃ T : Finset ι,
    (1 - δ) * (Fintype.card ι : ℝ) ≤ (T.card : ℝ) ∧
      (∀ i ∈ T, u₀ i = c₀ i) ∧ (∀ i ∈ T, u₁ i = c₁ i)

/-- Unfolding lemma for `HasCorrelatedAgreement`. -/
theorem hasCorrelatedAgreement_def (C : Submodule F (ι → F)) (u₀ u₁ : ι → F) (δ : ℝ) :
    HasCorrelatedAgreement C u₀ u₁ δ =
      (∃ c₀ ∈ C, ∃ c₁ ∈ C, ∃ T : Finset ι,
        (1 - δ) * (Fintype.card ι : ℝ) ≤ (T.card : ℝ) ∧
          (∀ i ∈ T, u₀ i = c₀ i) ∧ (∀ i ∈ T, u₁ i = c₁ i)) := by
  rfl

/-- Equivalence characterization for `HasCorrelatedAgreement`. -/
@[simp, grind =]
theorem hasCorrelatedAgreement_iff {C : Submodule F (ι → F)} {u₀ u₁ : ι → F} {δ : ℝ} :
    HasCorrelatedAgreement C u₀ u₁ δ ↔
      ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∃ T : Finset ι,
        (1 - δ) * (Fintype.card ι : ℝ) ≤ (T.card : ℝ) ∧
          (∀ i ∈ T, u₀ i = c₀ i) ∧ (∀ i ∈ T, u₁ i = c₁ i) := by
  rfl

variable [DecidableEq F]

/-- If $(u_0, u_1)$ has $\delta$-correlated agreement with a linear code $C$, then there exist
codewords $c_0, c_1 \in C$ such that every linear combination
$z_0 u_0 + z_1 u_1 \in \langle u_0, u_1\rangle$ lies within Hamming distance at most
$\delta |\iota|$ of the corresponding codeword $z_0 c_0 + z_1 c_1 \in C$. -/
theorem HasCorrelatedAgreement.exists_mem_hammingDist_combination_le {C : Submodule F (ι → F)}
    {u₀ u₁ : ι → F} {δ : ℝ} (h : HasCorrelatedAgreement C u₀ u₁ δ) :
    ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∀ z₀ z₁ : F,
      z₀ • c₀ + z₁ • c₁ ∈ C ∧
        (hammingDist (z₀ • u₀ + z₁ • u₁) (z₀ • c₀ + z₁ • c₁) : ℝ) ≤
          δ * (Fintype.card ι : ℝ) := by
  obtain ⟨c₀, hc₀, c₁, hc₁, T, hTcard, hu₀, hu₁⟩ := h
  refine ⟨c₀, hc₀, c₁, hc₁, fun z₀ z₁ ↦
    ⟨C.add_mem (C.smul_mem z₀ hc₀) (C.smul_mem z₁ hc₁), ?_⟩⟩
  have hsub : T ⊆ Finset.univ.filter
      (fun i ↦ (z₀ • u₀ + z₁ • u₁) i = (z₀ • c₀ + z₁ • c₁) i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
      hu₀ i hi, hu₁ i hi]
  have hagr : T.card ≤ hammingAgreement (z₀ • u₀ + z₁ • u₁) (z₀ • c₀ + z₁ • c₁) := by
    rw [hammingAgreement_def]
    exact Finset.card_le_card hsub
  have hpart := hammingDist_add_hammingAgreement (z₀ • u₀ + z₁ • u₁) (z₀ • c₀ + z₁ • c₁)
  have hle_nat : hammingDist (z₀ • u₀ + z₁ • u₁) (z₀ • c₀ + z₁ • c₁) + T.card ≤
      Fintype.card ι := by
    omega
  have hle_real : (hammingDist (z₀ • u₀ + z₁ • u₁) (z₀ • c₀ + z₁ • c₁) : ℝ) + (T.card : ℝ) ≤
      (Fintype.card ι : ℝ) := by
    exact_mod_cast hle_nat
  linarith

/-- Affine-line specialization of correlated agreement: if $(f, g)$ has $\delta$-correlated
agreement with $C$, then there exist $c_0, c_1 \in C$ such that for every $z \in F$, the codeword
$c_0 + z c_1 \in C$ tracks the affine-line point $f + z g \in L_{f, g}$ within Hamming distance
$\delta |\iota|$. -/
theorem HasCorrelatedAgreement.exists_mem_hammingDist_affineLine_le {C : Submodule F (ι → F)}
    {f g : ι → F} {δ : ℝ} (h : HasCorrelatedAgreement C f g δ) :
    ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∀ z : F,
      c₀ + z • c₁ ∈ C ∧
        (hammingDist (f + z • g) (c₀ + z • c₁) : ℝ) ≤ δ * (Fintype.card ι : ℝ) := by
  obtain ⟨c₀, hc₀, c₁, hc₁, hcomb⟩ := h.exists_mem_hammingDist_combination_le
  refine ⟨c₀, hc₀, c₁, hc₁, fun z ↦ ?_⟩
  simpa [one_smul] using hcomb 1 z

end ProximityGap

/-! ### Concrete example for angular unique decoding -/

/-- Concrete example instantiating `angular_unique_decoding_projectivization` on the
non-binary ternary repetition code $C = \{(a, a, a) : a \in \mathbb{F}_3\} \subseteq \mathbb{F}_3^3$
($q = 3 \ge 3$, $n = 3$, minimum distance $d = 3$) and received word
$u = (2, 2, 1) \in \mathbb{F}_3^3 \setminus \{0\}$:
$\mathrm{angle}_H(u, C) = 1 < 3 / 2 = d / 2$, and there is a unique projective codeword
$p \in \mathbb{P}(C)$ at Hamming angle $1$ from $u$ (represented equally by $(1, 1, 1)$ and
$(2, 2, 2)$). -/
theorem ternary_repetition_angular_decoding_benchmark :
    let C := TauCeti.repetitionCode (ZMod 3) (Fin 3)
    let u : Fin 3 → ZMod 3 := ![2, 2, 1]
    u ≠ 0 ∧
      Set.hammingMinDist (C : Set (Fin 3 → ZMod 3)) = 3 ∧
      hammingAngleToSet u (C : Set (Fin 3 → ZMod 3)) = 1 ∧
      (hammingAngleToSet u (C : Set (Fin 3 → ZMod 3)) : ℝ) <
        (Set.hammingMinDist (C : Set (Fin 3 → ZMod 3)) : ℝ) / 2 ∧
      ∃! p : Projectivization (ZMod 3) C, hammingAngleProjectiveCodeword u p = 1 := by
  dsimp only
  let C := TauCeti.repetitionCode (ZMod 3) (Fin 3)
  let u : Fin 3 → ZMod 3 := ![2, 2, 1]
  have hu : u ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    revert h0
    decide
  have hd : Set.hammingMinDist (C : Set (Fin 3 → ZMod 3)) = 3 := by
    rw [TauCeti.hammingMinDist_repetitionCode]
    rfl
  have hc₂ : Function.const (Fin 3) (2 : ZMod 3) ∈ C :=
    (TauCeti.mem_repetitionCode (ZMod 3) (Fin 3)).mpr ⟨2, rfl⟩
  have hc₂0 : Function.const (Fin 3) (2 : ZMod 3) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    revert h0
    decide
  have hC : C ≠ ⊥ := fun hbot ↦ hc₂0 ((Submodule.mem_bot (ZMod 3)).mp (hbot ▸ hc₂))
  have hang : hammingAngleToSet u (C : Set (Fin 3 → ZMod 3)) = 1 := by
    apply le_antisymm
    · have hdist₂ : hammingDist u (Function.const (Fin 3) (2 : ZMod 3)) = 1 := by decide
      exact (hammingAngleToSet_le hc₂ hc₂0).trans
        ((hammingAngle_le_hammingDist u _).trans_eq hdist₂)
    · obtain ⟨c, hcC, -, hdist⟩ := exists_mem_ne_zero_hammingDist_eq_hammingAngleToSet u hC
      rw [← hdist]
      obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode (ZMod 3) (Fin 3)).mp hcC
      have hdec : ∀ b : ZMod 3, 1 ≤ hammingDist u (Function.const (Fin 3) b) := by decide
      exact hdec a
  have hlt : (hammingAngleToSet u (C : Set (Fin 3 → ZMod 3)) : ℝ) <
      (Set.hammingMinDist (C : Set (Fin 3 → ZMod 3)) : ℝ) / 2 := by
    rw [hang, hd]
    norm_num
  refine ⟨hu, hd, hang, hlt, ?_⟩
  simpa [hang] using angular_unique_decoding_projectivization hlt

end Papers.arxiv_2605_12216
