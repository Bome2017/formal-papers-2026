module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Sai Mineesh Reddy, Navin Kashyap,
   "Asymptotically good CSS codes that realize the logical transversal Clifford group
   fault-tolerantly", arXiv:2601.08568 (v2), https://arxiv.org/abs/2601.08568. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08568.Preliminaries
public import Papers.arxiv_2601_08568.SignedCSS
public import Papers.arxiv_2601_08568.DivisibleCSS
public import Papers.arxiv_2601_08568.DivisibleRepetition
public import PaperLib.InformationTheory.Coding.TypeIIAsymptotic
public import Mathlib.Order.LiminfLimsup

import TauCeti.InformationTheory.Coding.Binary.TypeII
import TauCeti.InformationTheory.Coding.InformationSet
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.FinCases

/-!
# Asymptotically Good Divisible CSS Codes (`arXiv:2601.08568v2`, §3.3)

This module formalizes the asymptotic coding definitions, Lemma 8, the sharp rate/distance
analysis, and Remark 9 (linear stabilizer weights) from Section 3.3 of Reddy–Kashyap
(`arXiv:2601.08568v2`):

1. **Asymptotic code parameters (`codeRate`, `codeRelDist`, `IsAsymptoticallyGoodParams`,
   `IsAsymptoticallyGoodClassicalFamily`, `IsAsymptoticallyGoodCSSFamily`, `IsSelfDualCSS`)**:
   rate $k / n$, relative distance $d / n$, and strict positivity of $\liminf (k_i / n_i)$ and
   $\liminf (d_i / n_i)$ as $n_i \to \infty$.
2. **Lemma 8 (`lemma_8`)**: for every integer $l \ge 1$, there exists a family of asymptotically
   good CSS codes in which physical transversal $R_Z(\pi / 2^l)$ realizes logical transversal
   $S^{\dagger}$, constructed unconditionally from the Type II Gilbert–Varshamov family
   `InformationTheory.exists_typeII_code_family_sixteenth` with $m = 2$ and $p = l - 1$.
3. **Sharp asymptotic rate & distance analysis (`lemma_8_sharp_asymptotic_bound`,
   `lemma_8_proof_rate_bound_false`)**: proves that for $t_i = \lfloor \frac{1}{2} \min\{k_i, d_i\}
   \rfloor$ and $d_i / n_i \to \delta \in (0, 1/2)$, the Step-2 CSS family has asymptotic rate and
   asymptotic relative distance equal to $\frac{\delta / 2}{2^p (1 - \delta / 2)} =
   \frac{\delta}{2^p (2 - \delta)} > 0$, which is strictly smaller than
   $\frac{\delta}{2^p (1 - \delta)}$.
4. **Remark 9 (`linear_stabilizer_weights_remark`)**: the Lemma 8 family contains nonzero $X$-
   and $Z$-stabilizers whose weights scale linearly with the number of physical qubits, so it does
   not form a quantum LDPC family.
-/

public section

namespace Papers.arxiv_2601_08568

open Filter InformationTheory QuantumInformation TauCeti
open scoped Topology

section AsymptoticDefinitions

/-- Rate $k / n$ of a classical $[n, k, d]_2$ or quantum $[[n, k, d]]_2$ code. -/
noncomputable def codeRate (n k : ℕ) : ℝ := (k : ℝ) / (n : ℝ)

lemma codeRate_def (n k : ℕ) : codeRate n k = (k : ℝ) / (n : ℝ) := by rfl

/-- Relative distance $d / n$ of a classical $[n, k, d]_2$ or quantum $[[n, k, d]]_2$ code. -/
noncomputable def codeRelDist (n d : ℕ) : ℝ := (d : ℝ) / (n : ℝ)

lemma codeRelDist_def (n d : ℕ) : codeRelDist n d = (d : ℝ) / (n : ℝ) := by rfl

/-- A sequence of code parameters $([[n_i, k_i, d_i]]_2)_{i \in \mathbb{N}}$ is asymptotically good
if $n_i \to \infty$, $\liminf_{i \to \infty} k_i / n_i > 0$, and
$\liminf_{i \to \infty} d_i / n_i > 0$. -/
def IsAsymptoticallyGoodParams (n k d : ℕ → ℕ) : Prop :=
  Tendsto n atTop atTop ∧
    0 < liminf (fun i ↦ codeRate (n i) (k i)) atTop ∧
    0 < liminf (fun i ↦ codeRelDist (n i) (d i)) atTop

lemma isAsymptoticallyGoodParams_iff (n k d : ℕ → ℕ) :
    IsAsymptoticallyGoodParams n k d ↔
      Tendsto n atTop atTop ∧
        0 < liminf (fun i ↦ codeRate (n i) (k i)) atTop ∧
        0 < liminf (fun i ↦ codeRelDist (n i) (d i)) atTop := by
  exact Iff.rfl

/-- Asymptotic goodness for a sequence of classical binary linear codes $(C_i)_{i \in \mathbb{N}}$.
-/
def IsAsymptoticallyGoodClassicalFamily {n : ℕ → ℕ}
    (C : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (n i))) : Prop :=
  IsAsymptoticallyGoodParams n
    (fun i ↦ Module.finrank (ZMod 2) (C i))
    (fun i ↦ (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist)

lemma isAsymptoticallyGoodClassicalFamily_iff {n : ℕ → ℕ}
    (C : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (n i))) :
    IsAsymptoticallyGoodClassicalFamily C ↔
      IsAsymptoticallyGoodParams n
        (fun i ↦ Module.finrank (ZMod 2) (C i))
        (fun i ↦ (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist) := by
  exact Iff.rfl

/-- Asymptotic goodness for a sequence of CSS codes $(\mathrm{CSS}(C_{1,i}, C_{2,i}))_{i \in
\mathbb{N}}$. -/
def IsAsymptoticallyGoodCSSFamily {n : ℕ → ℕ}
    (C₁ C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (n i))) : Prop :=
  (∀ i, C₂ i ≤ C₁ i) ∧
    IsAsymptoticallyGoodParams n
      (fun i ↦ Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i))
      (fun i ↦ cssMinDist (C₁ i) (C₂ i))

lemma isAsymptoticallyGoodCSSFamily_iff {n : ℕ → ℕ}
    (C₁ C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (n i))) :
    IsAsymptoticallyGoodCSSFamily C₁ C₂ ↔
      (∀ i, C₂ i ≤ C₁ i) ∧
        IsAsymptoticallyGoodParams n
          (fun i ↦ Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i))
          (fun i ↦ cssMinDist (C₁ i) (C₂ i)) := by
  exact Iff.rfl

/-- A CSS code $\mathrm{CSS}(C_1, C_2)$ is self-dual if $C_2 = C_1^{\perp}$ (§3.3). -/
def IsSelfDualCSS {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) : Prop :=
  C₂ = C₁.euclideanDual

lemma isSelfDualCSS_iff {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) :
    IsSelfDualCSS C₁ C₂ ↔ C₂ = C₁.euclideanDual := by
  exact Iff.rfl

end AsymptoticDefinitions

section Helpers

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

private lemma le_liminf_of_bounded_eventually {f : ℕ → ℝ} {M : ℝ} (hfM : ∀ i, f i ≤ M)
    {c : ℝ} (hc : ∀ᶠ i in atTop, c ≤ f i) : c ≤ liminf f atTop :=
  le_liminf_of_le
    ⟨M, fun a (ha : ∀ᶠ i : ℕ in atTop, a ≤ f i) ↦ let ⟨i, hi⟩ := ha.exists; hi.trans (hfM i)⟩
    hc

private lemma natCast_le_div_of_mul_le {a b : ℕ} {q : ℝ} (hb : 0 < b)
    (h : (a : ℝ) ≤ q * (b : ℝ)) : (a : ℝ) / (b : ℝ) ≤ q :=
  (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr h

private lemma hammingNorm_eq_sum_ite {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    hammingNorm v = ∑ i : ι, if v i ≠ 0 then 1 else 0 := by
  classical
  rw [hammingNorm, Finset.card_filter]

private lemma cssMinDist_le_card {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) :
    cssMinDist C₁ C₂ ≤ n := by
  by_cases hsub : C₁ ≤ C₂
  · rw [cssMinDist_def, cssXDist_eq_zero_of_le hsub, min_eq_left (Nat.zero_le _)]
    exact Nat.zero_le n
  · obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.not_le_iff_exists.mp hsub
    have hx_le : hammingNorm x ≤ n := by
      simpa using (hammingNorm_le_card_fintype : hammingNorm x ≤ Fintype.card (Fin n))
    rw [cssMinDist_def]
    exact (min_le_left _ _).trans ((cssXDist_le_hammingNorm hx1 hx2).trans hx_le)

private lemma div_four_mul_64_le {i t : ℕ} (hi : 1 ≤ i) (ht : (i + 3) / 4 ≤ t) :
    8 * (i + 3) ≤ 64 * t := by
  have hmod := Nat.div_add_mod (i + 3) 4
  have hlt : (i + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
  omega

/-- Elementary 3-word shortening/Plotkin upper bound: any binary linear code $C \le \mathbb{F}_2^n$
with $\dim C \ge 2$ and $C \ne \perp$ satisfies $3 d_{\min}(C) \le 2n - 2 \dim C + 4$. -/
theorem binaryCode_three_mul_hammingMinDist_le {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (hk : 2 ≤ Module.finrank (ZMod 2) C) (hC : C ≠ ⊥) :
    3 * (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 2 * n - 2 * Module.finrank (ZMod 2) C + 4 := by
  classical
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C
  have hs_card : Fintype.card s = Module.finrank (ZMod 2) C := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hs.ncard_eq_finrank]
  have h1lt : 1 < Fintype.card s := by omega
  obtain ⟨i₁, i₂, hi12⟩ := Fintype.one_lt_card_iff.mp h1lt
  let e : C ≃ (s → ZMod 2) := Equiv.ofBijective _ ((TauCeti.isInformationSet_def C s).mp hs)
  let v₁ : C := e.symm (Pi.single (M := fun _ : s ↦ ZMod 2) i₁ 1)
  let v₂ : C := e.symm (Pi.single (M := fun _ : s ↦ ZMod 2) i₂ 1)
  have hv₁_spec : ∀ i : s, v₁.1 i.1 = Pi.single (M := fun _ : s ↦ ZMod 2) i₁ 1 i := fun i ↦
    congrFun (e.apply_symm_apply (Pi.single (M := fun _ : s ↦ ZMod 2) i₁ 1)) i
  have hv₂_spec : ∀ i : s, v₂.1 i.1 = Pi.single (M := fun _ : s ↦ ZMod 2) i₂ 1 i := fun i ↦
    congrFun (e.apply_symm_apply (Pi.single (M := fun _ : s ↦ ZMod 2) i₂ 1)) i
  have hv₁_ne : v₁.1 ≠ 0 := fun h0 ↦ by
    have h := hv₁_spec i₁
    rw [h0, Pi.zero_apply, Pi.single_eq_same] at h
    exact one_ne_zero h.symm
  have hv₂_ne : v₂.1 ≠ 0 := fun h0 ↦ by
    have h := hv₂_spec i₂
    rw [h0, Pi.zero_apply, Pi.single_eq_same] at h
    exact one_ne_zero h.symm
  have hv₁₂_ne : v₁.1 + v₂.1 ≠ 0 := fun h0 ↦ by
    have h1 := hv₁_spec i₁
    have h2 := hv₂_spec i₁
    have hsum := congrFun h0 i₁.1
    rw [Pi.add_apply, Pi.zero_apply, h1, h2, Pi.single_eq_same,
      Pi.single_eq_of_ne hi12, add_zero] at hsum
    exact one_ne_zero hsum
  have hadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  have hd1 : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm v₁.1 :=
    (Set.le_hammingMinDist_iff_hammingNorm hadd).mp le_rfl v₁.1 v₁.2 hv₁_ne
  have hd2 : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm v₂.1 :=
    (Set.le_hammingMinDist_iff_hammingNorm hadd).mp le_rfl v₂.1 v₂.2 hv₂_ne
  have hd3 : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm (v₁.1 + v₂.1) :=
    (Set.le_hammingMinDist_iff_hammingNorm hadd).mp le_rfl (v₁.1 + v₂.1)
      (C.add_mem v₁.2 v₂.2) hv₁₂_ne
  let S₀ : Finset (Fin n) := ((Finset.univ.filter (· ∈ s)).erase i₁.1).erase i₂.1
  have hi₁_mem : i₁.1 ∈ Finset.univ.filter (· ∈ s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁.2⟩
  have hi₂_mem : i₂.1 ∈ (Finset.univ.filter (· ∈ s)).erase i₁.1 :=
    Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hi12.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₂.2⟩⟩
  have hS₀_card : S₀.card = Module.finrank (ZMod 2) C - 2 := by
    rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem hi₁_mem]
    have hfilt : (Finset.univ.filter (· ∈ s)).card = Module.finrank (ZMod 2) C := by
      rw [← hs_card, ← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
        fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hfilt]
    omega
  have hS₀_zero : ∀ j ∈ S₀,
      (if v₁.1 j ≠ 0 then 1 else 0) + (if v₂.1 j ≠ 0 then 1 else 0) +
        (if (v₁.1 + v₂.1) j ≠ 0 then 1 else 0) = 0 := by
    intro j hj
    have hj2 := Finset.mem_erase.mp hj
    have hj1 := Finset.mem_erase.mp hj2.2
    have hjs : j ∈ s := (Finset.mem_filter.mp hj1.2).2
    have h1 : v₁.1 j = 0 := by
      simpa [Pi.single_apply, Subtype.ext_iff, hj1.1] using hv₁_spec ⟨j, hjs⟩
    have h2 : v₂.1 j = 0 := by
      simpa [Pi.single_apply, Subtype.ext_iff, hj2.1] using hv₂_spec ⟨j, hjs⟩
    simp [h1, h2]
  have hcoord_le : ∀ j : Fin n,
      (if v₁.1 j ≠ 0 then 1 else 0) + (if v₂.1 j ≠ 0 then 1 else 0) +
        (if (v₁.1 + v₂.1) j ≠ 0 then 1 else 0) ≤ 2 := by
    intro j
    rcases zmod2_cases (v₁.1 j) with h1 | h1 <;>
      rcases zmod2_cases (v₂.1 j) with h2 | h2 <;>
      simp [h1, h2, show (1 + 1 : ZMod 2) = 0 by decide]
  have hsum_eq : hammingNorm v₁.1 + hammingNorm v₂.1 + hammingNorm (v₁.1 + v₂.1) =
      ∑ j : Fin n, ((if v₁.1 j ≠ 0 then 1 else 0) + (if v₂.1 j ≠ 0 then 1 else 0) +
        (if (v₁.1 + v₂.1) j ≠ 0 then 1 else 0)) := by
    rw [hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite, hammingNorm_eq_sum_ite,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsplit := Finset.sum_sdiff (Finset.subset_univ S₀)
    (f := fun j : Fin n ↦ (if v₁.1 j ≠ 0 then 1 else 0) + (if v₂.1 j ≠ 0 then 1 else 0) +
      (if (v₁.1 + v₂.1) j ≠ 0 then 1 else 0))
  have hS₀_sum : ∑ j ∈ S₀, ((if v₁.1 j ≠ 0 then 1 else 0) + (if v₂.1 j ≠ 0 then 1 else 0) +
      (if (v₁.1 + v₂.1) j ≠ 0 then 1 else 0)) = 0 :=
    Finset.sum_eq_zero hS₀_zero
  have hcompl_le : ∑ j ∈ Finset.univ \ S₀,
      ((if v₁.1 j ≠ 0 then 1 else 0) + (if v₂.1 j ≠ 0 then 1 else 0) +
        (if (v₁.1 + v₂.1) j ≠ 0 then 1 else 0)) ≤ 2 * (Finset.univ \ S₀).card := by
    calc ∑ j ∈ Finset.univ \ S₀, ((if v₁.1 j ≠ 0 then 1 else 0) + (if v₂.1 j ≠ 0 then 1 else 0) +
          (if (v₁.1 + v₂.1) j ≠ 0 then 1 else 0))
        ≤ ∑ _j ∈ Finset.univ \ S₀, 2 := Finset.sum_le_sum fun j _ ↦ hcoord_le j
      _ = 2 * (Finset.univ \ S₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_compl : (Finset.univ \ S₀).card = n - (Module.finrank (ZMod 2) C - 2) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S₀), Finset.card_univ,
      Fintype.card_fin, hS₀_card]
  have hfin_le : Module.finrank (ZMod 2) C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  omega

end Helpers

section Lemma8AndSharpAnalysis

/-- **Lemma 8** (§3.3): for each integer $l \ge 1$, there exists a family of asymptotically good
CSS codes in which the physical transversal $R_Z(\pi / 2^l)$ realizes the logical transversal
$S^{\dagger}$. -/
theorem lemma_8 (l : ℕ) (hl : 1 ≤ l) :
    ∃ (N K : ℕ → ℕ)
      (C₁ C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)))
      (y : ∀ i : ℕ, Fin (K i) → (Fin (N i) → ZMod 2)),
      (∀ i : ℕ, C₂ i ≤ C₁ i ∧ IsCosetBasis (C₁ i) (C₂ i) (y i)) ∧
      IsAsymptoticallyGoodCSSFamily C₁ C₂ ∧
      (∀ i : ℕ, RealizesLogicalUnitary (C₁ i) (C₂ i) 0 0 (y i)
        (transversalU (n := N i) (rzPowTwoU l))
        (transversalU (n := K i) phaseSU)⁻¹) := by
  classical
  obtain ⟨C, hC⟩ := InformationTheory.exists_typeII_code_family_sixteenth
  let p : ℕ := l - 1
  have hsys : ∀ i : ℕ, ∃ (hkn : Module.finrank (ZMod 2) (C i) ≤ 8 * (i + 3))
      (A : Matrix (Fin (Module.finrank (ZMod 2) (C i)))
        (Fin (8 * (i + 3) - Module.finrank (ZMod 2) (C i))) (ZMod 2)),
      (systematicCode hkn A).IsDivisible (2 ^ 2) ∧
      (systematicCode hkn A).IsSelfDual ∧
      (systematicCode hkn A : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        (C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist ∧
      ((systematicCode hkn A).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        ((C i).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
    intro i
    obtain ⟨hkn, _, A, _, hdiv_iff, hsd_iff, hd_eq, hdd_eq⟩ :=
      exists_isPermutationEquivalent_systematic (C i)
    have hdiv4 : (systematicCode hkn A).IsDivisible (2 ^ 2) := by
      rw [← hdiv_iff (2 ^ 2), show (2 ^ 2 : ℕ) = 4 by decide,
        LinearCode.isDivisible_four_iff_isDoublyEven]
      exact (hC i).1.isDoublyEven
    exact ⟨hkn, A, hdiv4, hsd_iff.mp (hC i).1.isSelfDual, hd_eq, hdd_eq⟩
  let hkn : ∀ i : ℕ, Module.finrank (ZMod 2) (C i) ≤ 8 * (i + 3) := fun i ↦
    (hsys i).choose
  let A : ∀ i : ℕ, Matrix (Fin (Module.finrank (ZMod 2) (C i)))
      (Fin (8 * (i + 3) - Module.finrank (ZMod 2) (C i))) (ZMod 2) := fun i ↦
    (hsys i).choose_spec.choose
  have hA_div : ∀ i : ℕ, (systematicCode (hkn i) (A i)).IsDivisible (2 ^ 2) := fun i ↦
    (hsys i).choose_spec.choose_spec.1
  have hA_d : ∀ i : ℕ,
      (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        (C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := fun i ↦
    (hsys i).choose_spec.choose_spec.2.2.1
  have hA_dd : ∀ i : ℕ,
      ((systematicCode (hkn i) (A i)).euclideanDual :
        Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        ((C i).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := fun i ↦
    (hsys i).choose_spec.choose_spec.2.2.2
  let t : ℕ → ℕ := fun i ↦ step1DefaultT (systematicCode (hkn i) (A i))
  have htk : ∀ i : ℕ, t i ≤ Module.finrank (ZMod 2) (C i) := fun i ↦ by
    simpa [t] using step1DefaultT_le_finrank (systematicCode (hkn i) (A i))
  have ht_d : ∀ i : ℕ,
      2 * t i ≤ (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ two_mul_step1DefaultT_le_hammingMinDist (systematicCode (hkn i) (A i))
  have ht_dd : ∀ i : ℕ,
      2 * t i ≤ ((systematicCode (hkn i) (A i)).euclideanDual :
        Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ two_mul_step1DefaultT_le_dual_hammingMinDist (systematicCode (hkn i) (A i))
  let N : ℕ → ℕ := fun i ↦ 2 ^ p * (8 * (i + 3) - t i)
  let K : ℕ → ℕ := t
  let C₁ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)) := fun i ↦
    repPowTwoCode p (step1Code₁ (htk i) (hkn i) (A i))
  let C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)) := fun i ↦
    repPowTwoCode p (step1Code₂ (htk i) (hkn i) (A i))
  let y : ∀ i : ℕ, Fin (K i) → (Fin (N i) → ZMod 2) := fun i j ↦
    repPowTwoVec p (step1CosetBasis (htk i) (hkn i) (A i) j)
  refine ⟨N, K, C₁, C₂, y, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · exact ⟨repPowTwoCode_mono p (step1Code₂_le_step1Code₁ (htk i) (hkn i) (A i)),
      repPowTwo_isCosetBasis p (isCosetBasis_step1 (htk i) (hkn i) le_rfl (hA_div i))⟩
  · have hbounds : ∀ i : ℕ, (i + 3) / 4 ≤ t i ∧ t i ≤ 4 * (i + 3) := by
      intro i
      have hdim_i : Module.finrank (ZMod 2) (C i) = 4 * (i + 3) := (hC i).2.1
      have hdist_ge : (i + 3 : ℝ) / 2 ≤
          ((C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist : ℝ) := by
        have h16 := (hC i).2.2.2
        have hpos : (0 : ℝ) < (8 * (i + 3) : ℕ) := by positivity
        rw [le_div_iff₀ hpos] at h16
        push_cast at h16 ⊢
        linarith
      have hdist_nat : (i + 3) / 2 ≤
          (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
        rw [hA_d i]
        have hcast : (((i + 3) / 2 : ℕ) : ℝ) ≤ (i + 3 : ℝ) / 2 := by
          simpa using
            (Nat.cast_div_le : (((i + 3) / 2 : ℕ) : ℝ) ≤ ((i + 3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
        exact_mod_cast hcast.trans hdist_ge
      have hdd_nat : (i + 3) / 2 ≤
          ((systematicCode (hkn i) (A i)).euclideanDual :
            Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
        rw [hA_dd i, (hC i).1.isSelfDual.euclideanDual_eq, ← hA_d i]
        exact hdist_nat
      have hfin_eq : Module.finrank (ZMod 2) (systematicCode (hkn i) (A i)) = 4 * (i + 3) := by
        rw [finrank_systematicCode, hdim_i]
      refine ⟨?_, ?_⟩
      · dsimp only [t]
        rw [step1DefaultT_def, hfin_eq]
        omega
      · have h1 := htk i
        omega
    have hN_ge : ∀ i : ℕ, 4 * (i + 3) ≤ N i := by
      intro i
      have ht_le := (hbounds i).2
      have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      dsimp only [N]
      calc 4 * (i + 3) = 1 * (4 * (i + 3)) := (one_mul _).symm
        _ ≤ 2 ^ p * (8 * (i + 3) - t i) := Nat.mul_le_mul h2p (by omega)
    have hN_pos : ∀ i : ℕ, 0 < N i := fun i ↦ lt_of_lt_of_le (by positivity) (hN_ge i)
    have hN_le : ∀ i : ℕ, N i ≤ 2 ^ p * (8 * (i + 3)) := fun i ↦
      Nat.mul_le_mul_left (2 ^ p) (Nat.sub_le _ _)
    have hN_tendsto : Tendsto N atTop atTop := by
      refine tendsto_atTop_mono hN_ge ?_
      rw [Filter.tendsto_atTop_atTop]
      exact fun b ↦ ⟨b, fun i hi ↦ by omega⟩
    have hrate_le1 : ∀ i : ℕ,
        codeRate (N i) (Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i)) ≤ 1 := by
      intro i
      obtain ⟨hdim1, hdim2⟩ := lemma_7_dim (htk i) (hkn i) le_rfl (hA_div i)
      obtain ⟨hr1, hr2⟩ := lemma_11_dim p (step1Code₁ (htk i) (hkn i) (A i))
        (step1Code₂ (htk i) (hkn i) (A i))
      have hsub : Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i) = t i := by
        dsimp only [C₁, C₂]
        rw [hr1, hr2, hdim1, hdim2, Nat.sub_sub_self (htk i)]
      rw [codeRate_def, hsub, div_le_one (Nat.cast_pos.mpr (hN_pos i))]
      have ht_le := (hbounds i).2
      have hN_lo := hN_ge i
      exact_mod_cast (by omega : t i ≤ N i)
    have hdist_le1 : ∀ i : ℕ, codeRelDist (N i) (cssMinDist (C₁ i) (C₂ i)) ≤ 1 := fun i ↦ by
      rw [codeRelDist_def, div_le_one (Nat.cast_pos.mpr (hN_pos i))]
      exact_mod_cast cssMinDist_le_card (C₁ i) (C₂ i)
    have hrate_ev : ∀ᶠ i in atTop,
        (1 : ℝ) / (64 * (2 ^ p : ℝ)) ≤
          codeRate (N i) (Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i)) := by
      refine eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
      obtain ⟨hdim1, hdim2⟩ := lemma_7_dim (htk i) (hkn i) le_rfl (hA_div i)
      obtain ⟨hr1, hr2⟩ := lemma_11_dim p (step1Code₁ (htk i) (hkn i) (A i))
        (step1Code₂ (htk i) (hkn i) (A i))
      have hsub : Module.finrank (ZMod 2) (C₁ i) - Module.finrank (ZMod 2) (C₂ i) = t i := by
        dsimp only [C₁, C₂]
        rw [hr1, hr2, hdim1, hdim2, Nat.sub_sub_self (htk i)]
      rw [codeRate_def, hsub]
      have ht_lo := (hbounds i).1
      have hN_hi := hN_le i
      have h64 : 8 * (i + 3) ≤ 64 * t i := div_four_mul_64_le hi ht_lo
      have hmul : (N i : ℝ) ≤ (64 * (2 ^ p : ℝ)) * (t i : ℝ) := by
        have hnat : N i ≤ 64 * 2 ^ p * t i := by
          calc N i ≤ 2 ^ p * (8 * (i + 3)) := hN_hi
            _ ≤ 2 ^ p * (64 * t i) := Nat.mul_le_mul_left (2 ^ p) h64
            _ = 64 * 2 ^ p * t i := by ring
        exact_mod_cast hnat
      have hpos64 : (0 : ℝ) < 64 * (2 ^ p : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos64 (Nat.cast_pos.mpr (hN_pos i)), one_mul]
      linarith
    have hdist_ev : ∀ᶠ i in atTop,
        (1 : ℝ) / (64 * (2 ^ p : ℝ)) ≤ codeRelDist (N i) (cssMinDist (C₁ i) (C₂ i)) := by
      refine eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
      have h13 := lemma_13_params (htk i) (hkn i) le_rfl p (hA_div i) (ht_d i) (ht_dd i)
      have hle_dist : t i ≤ cssMinDist (C₁ i) (C₂ i) := h13.2.2.2.2.2
      rw [codeRelDist_def]
      have ht_lo := (hbounds i).1
      have hN_hi := hN_le i
      have h64 : 8 * (i + 3) ≤ 64 * cssMinDist (C₁ i) (C₂ i) :=
        (div_four_mul_64_le hi ht_lo).trans (Nat.mul_le_mul_left 64 hle_dist)
      have hmul : (N i : ℝ) ≤ (64 * (2 ^ p : ℝ)) * (cssMinDist (C₁ i) (C₂ i) : ℝ) := by
        have hnat : N i ≤ 64 * 2 ^ p * cssMinDist (C₁ i) (C₂ i) := by
          calc N i ≤ 2 ^ p * (8 * (i + 3)) := hN_hi
            _ ≤ 2 ^ p * (64 * cssMinDist (C₁ i) (C₂ i)) := Nat.mul_le_mul_left (2 ^ p) h64
            _ = 64 * 2 ^ p * cssMinDist (C₁ i) (C₂ i) := by ring
        exact_mod_cast hnat
      have hpos64 : (0 : ℝ) < 64 * (2 ^ p : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos64 (Nat.cast_pos.mpr (hN_pos i)), one_mul]
      linarith
    refine ⟨fun i ↦ repPowTwoCode_mono p (step1Code₂_le_step1Code₁ (htk i) (hkn i) (A i)),
      hN_tendsto, ?_, ?_⟩
    · have hpos : (0 : ℝ) < 1 / (64 * (2 ^ p : ℝ)) := by positivity
      exact hpos.trans_le (le_liminf_of_bounded_eventually hrate_le1 hrate_ev)
    · have hpos : (0 : ℝ) < 1 / (64 * (2 ^ p : ℝ)) := by positivity
      exact hpos.trans_le (le_liminf_of_bounded_eventually hdist_le1 hdist_ev)
  · have hrot := lemma_16_rotation (htk i) (hkn i) le_rfl (hA_div i) (p := p) (l := l)
      (by omega : p ≤ l) (by omega : l + 1 ≤ 2 + p)
    have hlp : l - p = 1 := by omega
    simpa [N, K, C₁, C₂, y, hlp, rzPowTwo_one_eq_phaseS] using hrot

private lemma nat_div_two_mul_cast_eq {a : ℕ} :
    ((a / 2 : ℕ) : ℝ) = ((a : ℝ) - ((a % 2 : ℕ) : ℝ)) / 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod a 2)
  push_cast at h
  linarith

/-- **Sharp asymptotic rate & relative distance formula** (Lemma 8):
if $(C_i)_{i \in \mathbb{N}}$ is a family of $[n_i, k_i = n_i / 2, d_i]_2$ self-dual doubly-even
codes with $n_i \to \infty$ and $\lim_{i \to \infty} d_i / n_i = \delta \in (0, 1/2)$, then setting
$t_i = \lfloor \frac{1}{2} \min\{k_i, d_i\} \rfloor$, for every $p \in \mathbb{N}$ the Step-2 CSS
family $\mathrm{CSS}(C_{1,i}^{(p)}, C_{2,i}^{(p)})$ of block length $N_i = 2^p (n_i - t_i)$ has
asymptotic rate equal to $\frac{\delta}{2^p (2 - \delta)} > 0$. -/
theorem lemma_8_sharp_asymptotic_bound
    {n : ℕ → ℕ} (C : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (n i)))
    (hn : Tendsto n atTop atTop)
    (hsd : ∀ i, (C i).IsSelfDual)
    (hdim : ∀ i, 2 * Module.finrank (ZMod 2) (C i) = n i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hlim : Tendsto (fun i ↦ codeRelDist (n i)
      (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist) atTop (nhds δ))
    (p : ℕ) :
    let t : ℕ → ℕ := fun i ↦ step1DefaultT (C i)
    let N : ℕ → ℕ := fun i ↦ 2 ^ p * (n i - t i)
    Tendsto (fun i ↦ codeRate (N i) (t i)) atTop (nhds (δ / (2 ^ p * (2 - δ)))) ∧
      0 < δ / (2 ^ p * (2 - δ)) ∧
      δ / (2 ^ p * (2 - δ)) < δ / (2 ^ p * (1 - δ)) := by
  intro t N
  have h2δ : 0 < 2 - δ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hpos_sharp : 0 < δ / (2 ^ p * (2 - δ)) := div_pos hδ0 (mul_pos h2p_pos h2δ)
  have hlt_paper : δ / (2 ^ p * (2 - δ)) < δ / (2 ^ p * (1 - δ)) := by
    refine div_lt_div_of_pos_left hδ0 (mul_pos h2p_pos h1δ) ?_
    nlinarith
  refine ⟨?_, hpos_sharp, hlt_paper⟩
  have htn : Tendsto (fun i ↦ (t i : ℝ) / (n i : ℝ)) atTop (nhds (δ / 2)) := by
    have hev_min : ∀ᶠ i in atTop,
        min (Module.finrank (ZMod 2) (C i))
          (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist =
          (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist := by
      have hlt : ∀ᶠ i in atTop,
          codeRelDist (n i) (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist < 1 / 2 :=
        hlim.eventually (gt_mem_nhds hδ1)
      have hn_pos : ∀ᶠ i in atTop, 0 < n i := hn.eventually_gt_atTop 0
      filter_upwards [hlt, hn_pos] with i hlt_i hnpos_i
      rw [codeRelDist_def, div_lt_iff₀ (Nat.cast_pos.mpr hnpos_i)] at hlt_i
      have hdk : (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist ≤
          Module.finrank (ZMod 2) (C i) := by
        have h2k : ((Module.finrank (ZMod 2) (C i) : ℕ) : ℝ) = (n i : ℝ) / 2 := by
          have h := congrArg (Nat.cast (R := ℝ)) (hdim i)
          push_cast at h
          linarith
        exact_mod_cast (by linarith :
          ((C i : Set (Fin (n i) → ZMod 2)).hammingMinDist : ℝ) ≤
            Module.finrank (ZMod 2) (C i))
      exact min_eq_right hdk
    have ht_eq : ∀ᶠ i in atTop,
        (t i : ℝ) / (n i : ℝ) =
          codeRelDist (n i) (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist / 2 -
            ((((C i : Set (Fin (n i) →
              ZMod 2)).hammingMinDist % 2 : ℕ) : ℝ) / (2 * (n i : ℝ))) := by
      have hn_pos : ∀ᶠ i in atTop, 0 < n i := hn.eventually_gt_atTop 0
      filter_upwards [hev_min, hn_pos] with i hmin hnpos_i
      have ht_nat : t i = (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist / 2 := by
        dsimp only [t]
        rw [step1DefaultT_def, (hsd i).euclideanDual_eq, hmin, min_self]
      rw [ht_nat, nat_div_two_mul_cast_eq, codeRelDist_def]
      have hn0 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos_i.ne'
      field_simp [hn0]
    have hrem : Tendsto (fun i ↦
        ((((C i : Set (Fin (n i) → ZMod 2)).hammingMinDist % 2 : ℕ) : ℝ) / (2 * (n i : ℝ))))
        atTop (nhds 0) := by
      have hn_real : Tendsto (fun i ↦ (n i : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hn
      have h2n : Tendsto (fun i ↦ 2 * (n i : ℝ)) atTop atTop :=
        hn_real.const_mul_atTop (by norm_num)
      have hupper : Tendsto (fun i ↦ (1 : ℝ) / (2 * (n i : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop h2n
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun i ↦ by positivity) ?_
      refine eventually_atTop.mpr ⟨0, fun i _ ↦ ?_⟩
      gcongr
      have hmod : (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist % 2 ≤ 1 := by omega
      exact_mod_cast hmod
    have hsub := (hlim.div_const 2).sub hrem
    rw [sub_zero] at hsub
    exact hsub.congr' (ht_eq.mono fun _ h ↦ h.symm)
  have hev_eq : ∀ᶠ i in atTop,
      codeRate (N i) (t i) =
        ((t i : ℝ) / (n i : ℝ)) / ((2 ^ p : ℝ) * (1 - (t i : ℝ) / (n i : ℝ))) := by
    have hn_pos : ∀ᶠ i in atTop, 0 < n i := hn.eventually_gt_atTop 0
    filter_upwards [hn_pos] with i hnpos_i
    have hti_le : t i ≤ n i := by
      have h1 := step1DefaultT_le_finrank (C i)
      have h2 := hdim i
      change t i ≤ Module.finrank (ZMod 2) (C i) at h1
      omega
    rw [codeRate_def]
    dsimp only [N]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hti_le]
    have hn0 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos_i.ne'
    field_simp [hn0]
  have hlim_rat : Tendsto (fun i ↦
      ((t i : ℝ) / (n i : ℝ)) / ((2 ^ p : ℝ) * (1 - (t i : ℝ) / (n i : ℝ))))
      atTop (nhds ((δ / 2) / ((2 ^ p : ℝ) * (1 - δ / 2)))) := by
    refine Tendsto.div htn (tendsto_const_nhds.mul (tendsto_const_nhds.sub htn)) ?_
    have hne : (1 - δ / 2) ≠ 0 := by linarith
    exact mul_ne_zero (pow_ne_zero p two_ne_zero) hne
  have halg : (δ / 2) / ((2 ^ p : ℝ) * (1 - δ / 2)) = δ / (2 ^ p * (2 - δ)) := by
    have h2 : (2 - δ) ≠ 0 := by linarith
    have h2p : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p two_ne_zero
    field_simp [h2, h2p]
  rw [halg] at hlim_rat
  exact hlim_rat.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- **Strictness of the Lemma 8 rate formula**: there exists a family of self-dual doubly-even
binary linear codes $(C_i)_{i \in \mathbb{N}}$ with $n_i \to \infty$, $k_i = n_i / 2$, and
$\lim_{i \to \infty} d_i / n_i = \delta \in (0, 1/2)$ whose Step-2 CSS family has asymptotic rate
$\frac{\delta}{2^p (2 - \delta)} < \frac{\delta}{2^p (1 - \delta)}$. -/
theorem lemma_8_proof_rate_bound_false :
    ∃ (n : ℕ → ℕ) (C : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (n i))) (δ : ℝ),
      Tendsto n atTop atTop ∧
      (∀ i, BinaryCode.IsTypeII (C i)) ∧
      (∀ i, 2 * Module.finrank (ZMod 2) (C i) = n i) ∧
      0 < δ ∧ δ < 1 / 2 ∧
      Tendsto (fun i ↦ codeRelDist (n i)
        (C i : Set (Fin (n i) → ZMod 2)).hammingMinDist) atTop (nhds δ) ∧
      (∀ p : ℕ,
        let t : ℕ → ℕ := fun i ↦ step1DefaultT (C i)
        let N : ℕ → ℕ := fun i ↦ 2 ^ p * (n i - t i)
        liminf (fun i ↦ codeRate (N i) (t i)) atTop = δ / (2 ^ p * (2 - δ)) ∧
        liminf (fun i ↦ codeRate (N i) (t i)) atTop < δ / (2 ^ p * (1 - δ))) := by
  obtain ⟨C₀, hC₀⟩ := InformationTheory.exists_typeII_code_family_sixteenth
  let n₀ : ℕ → ℕ := fun i ↦ 8 * (i + 3)
  let x : ℕ → ℝ := fun i ↦ codeRelDist (n₀ i)
    (C₀ i : Set (Fin (n₀ i) → ZMod 2)).hammingMinDist
  have hx_mem : ∀ i : ℕ, x i ∈ Set.Icc (1 / 16 : ℝ) (1 / 2 : ℝ) := by
    intro i
    have hlo : (1 / 16 : ℝ) ≤ x i := (hC₀ i).2.2.2
    have hk2 : 2 ≤ Module.finrank (ZMod 2) (C₀ i) := by rw [(hC₀ i).2.1]; omega
    have hne : C₀ i ≠ ⊥ := fun hbot ↦ by
      have h4 := (hC₀ i).2.1
      rw [hbot, finrank_bot] at h4
      omega
    have h3d := binaryCode_three_mul_hammingMinDist_le (C₀ i) hk2 hne
    rw [(hC₀ i).2.1] at h3d
    have hhi : x i ≤ 1 / 2 := by
      dsimp only [x]
      rw [codeRelDist_def]
      refine natCast_le_div_of_mul_le (by positivity) ?_
      have hnat : 2 * (C₀ i : Set (Fin (n₀ i) → ZMod 2)).hammingMinDist ≤ n₀ i := by
        change 3 * (C₀ i : Set (Fin (n₀ i) → ZMod 2)).hammingMinDist ≤
          2 * (8 * (i + 3)) - 2 * (4 * (i + 3)) + 4 at h3d
        change 2 * (C₀ i : Set (Fin (n₀ i) → ZMod 2)).hammingMinDist ≤ 8 * (i + 3)
        omega
      have hreal : (2 : ℝ) *
          ((C₀ i : Set (Fin (n₀ i) → ZMod 2)).hammingMinDist : ℝ) ≤ (n₀ i : ℝ) := by
        exact_mod_cast hnat
      linarith
    exact ⟨hlo, hhi⟩
  obtain ⟨δ, hδ_icc, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hx_mem
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) hδ_icc.1
  have hδ1 : δ < 1 / 2 := by
    have hle : ∀ i : ℕ, (x ∘ φ) i ≤ 1 / 3 + 4 / (3 * (n₀ (φ i) : ℝ)) := by
      intro i
      have hk2 : 2 ≤ Module.finrank (ZMod 2) (C₀ (φ i)) := by rw [(hC₀ (φ i)).2.1]; omega
      have hne : C₀ (φ i) ≠ ⊥ := fun hbot ↦ by
        have h4 := (hC₀ (φ i)).2.1
        rw [hbot, finrank_bot] at h4
        omega
      have h3d := binaryCode_three_mul_hammingMinDist_le (C₀ (φ i)) hk2 hne
      rw [(hC₀ (φ i)).2.1] at h3d
      have hn_pos : (0 : ℝ) < n₀ (φ i) := by dsimp only [n₀]; positivity
      change codeRelDist (n₀ (φ i))
        (C₀ (φ i) : Set (Fin (n₀ (φ i)) → ZMod 2)).hammingMinDist ≤ _
      rw [codeRelDist_def]
      refine natCast_le_div_of_mul_le (by dsimp only [n₀]; positivity) ?_
      have h3dR : 3 * ((C₀ (φ i) : Set (Fin (n₀ (φ i)) → ZMod 2)).hammingMinDist : ℝ) ≤
          (n₀ (φ i) : ℝ) + 4 := by
        have h3d' : 3 * (C₀ (φ i) : Set (Fin (n₀ (φ i)) → ZMod 2)).hammingMinDist ≤
            n₀ (φ i) + 4 := by
          change 3 * (C₀ (φ i) : Set (Fin (n₀ (φ i)) → ZMod 2)).hammingMinDist ≤
            2 * (8 * (φ i + 3)) - 2 * (4 * (φ i + 3)) + 4 at h3d
          change 3 * (C₀ (φ i) : Set (Fin (n₀ (φ i)) → ZMod 2)).hammingMinDist ≤
            8 * (φ i + 3) + 4
          omega
        exact_mod_cast h3d'
      have hn0 : (n₀ (φ i) : ℝ) ≠ 0 := hn_pos.ne'
      calc ((C₀ (φ i) : Set (Fin (n₀ (φ i)) → ZMod 2)).hammingMinDist : ℝ)
          ≤ ((n₀ (φ i) : ℝ) + 4) / 3 := by linarith
        _ = (1 / 3 + 4 / (3 * (n₀ (φ i) : ℝ))) * (n₀ (φ i) : ℝ) := by field_simp [hn0]
    have hn_tend : Tendsto (fun i ↦ (n₀ (φ i) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp <|
        tendsto_atTop_mono (fun i ↦ by dsimp only [n₀]; omega) hφ_mono.tendsto_atTop
    have hupper : Tendsto (fun i ↦ 1 / 3 + 4 / (3 * (n₀ (φ i) : ℝ))) atTop (nhds (1 / 3)) := by
      have h0 : Tendsto (fun i ↦ 4 / (3 * (n₀ (φ i) : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (hn_tend.const_mul_atTop (by norm_num))
      simpa using tendsto_const_nhds.add h0
    have hδ_le : δ ≤ 1 / 3 := le_of_tendsto_of_tendsto' hφ_lim hupper hle
    linarith
  let n : ℕ → ℕ := fun i ↦ n₀ (φ i)
  let C : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (n i)) := fun i ↦ C₀ (φ i)
  have hn_tend : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i ↦ by dsimp only [n, n₀]; omega) hφ_mono.tendsto_atTop
  have hsd : ∀ i : ℕ, (C i).IsSelfDual := fun i ↦ (hC₀ (φ i)).1.isSelfDual
  have hdim : ∀ i : ℕ, 2 * Module.finrank (ZMod 2) (C i) = n i := fun i ↦ by
    dsimp only [C, n, n₀]
    rw [(hC₀ (φ i)).2.1]
    ring
  refine ⟨n, C, δ, hn_tend, fun i ↦ (hC₀ (φ i)).1, hdim, hδ0, hδ1, hφ_lim, fun p ↦ ?_⟩
  obtain ⟨hrate_lim, _, hlt⟩ :=
    lemma_8_sharp_asymptotic_bound C hn_tend hsd hdim hδ0 hδ1 hφ_lim p
  have hlim_eq : liminf (fun i ↦ codeRate (2 ^ p * (n i - step1DefaultT (C i)))
      (step1DefaultT (C i))) atTop = δ / (2 ^ p * (2 - δ)) :=
    hrate_lim.liminf_eq
  exact ⟨hlim_eq, hlim_eq ▸ hlt⟩

/-- **Remark 9** (§3.3): in the Lemma 8 CSS family ($l \ge 1$, $p = l - 1$), for all $i \ge 1$
there exist nonzero $X$- and $Z$-stabilizers whose Hamming weights scale linearly with the number
of physical qubits $N_i = 2^p (n_i - t_i)$, so the family is not quantum LDPC. -/
theorem linear_stabilizer_weights_remark (l : ℕ) (hl : 1 ≤ l) :
    ∃ (N : ℕ → ℕ) (C₁ C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i))) (cX cZ : ℝ),
      0 < cX ∧ 0 < cZ ∧
      (∀ i : ℕ, C₂ i ≤ C₁ i) ∧
      Tendsto N atTop atTop ∧
      (∀ᶠ i in atTop,
        (∃ x ∈ C₂ i, x ≠ 0 ∧
          signedPauliX 0 x ∈ signedCSSStabilizerGroup (C₁ i) (C₂ i) 0 0 ∧
          cX * (N i : ℝ) ≤ (hammingNorm x : ℝ)) ∧
        (∃ z ∈ (C₁ i).euclideanDual, z ≠ 0 ∧
          signedPauliZ 0 z ∈ signedCSSStabilizerGroup (C₁ i) (C₂ i) 0 0 ∧
          cZ * (N i : ℝ) ≤ (hammingNorm z : ℝ))) := by
  classical
  obtain ⟨C, hC⟩ := InformationTheory.exists_typeII_code_family_sixteenth
  let p : ℕ := l - 1
  have hsys : ∀ i : ℕ, ∃ (hkn : Module.finrank (ZMod 2) (C i) ≤ 8 * (i + 3))
      (A : Matrix (Fin (Module.finrank (ZMod 2) (C i)))
        (Fin (8 * (i + 3) - Module.finrank (ZMod 2) (C i))) (ZMod 2)),
      (systematicCode hkn A).IsDivisible (2 ^ 2) ∧
      (systematicCode hkn A).IsSelfDual ∧
      (systematicCode hkn A : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        (C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist ∧
      ((systematicCode hkn A).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        ((C i).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
    intro i
    obtain ⟨hkn, _, A, _, hdiv_iff, hsd_iff, hd_eq, hdd_eq⟩ :=
      exists_isPermutationEquivalent_systematic (C i)
    have hdiv4 : (systematicCode hkn A).IsDivisible (2 ^ 2) := by
      rw [← hdiv_iff (2 ^ 2), show (2 ^ 2 : ℕ) = 4 by decide,
        LinearCode.isDivisible_four_iff_isDoublyEven]
      exact (hC i).1.isDoublyEven
    exact ⟨hkn, A, hdiv4, hsd_iff.mp (hC i).1.isSelfDual, hd_eq, hdd_eq⟩
  let hkn : ∀ i : ℕ, Module.finrank (ZMod 2) (C i) ≤ 8 * (i + 3) := fun i ↦ (hsys i).choose
  let A : ∀ i : ℕ, Matrix (Fin (Module.finrank (ZMod 2) (C i)))
      (Fin (8 * (i + 3) - Module.finrank (ZMod 2) (C i))) (ZMod 2) :=
    fun i ↦ (hsys i).choose_spec.choose
  have hA_d : ∀ i : ℕ,
      (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        (C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ (hsys i).choose_spec.choose_spec.2.2.1
  have hA_dd : ∀ i : ℕ,
      ((systematicCode (hkn i) (A i)).euclideanDual :
        Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist =
        ((C i).euclideanDual : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ (hsys i).choose_spec.choose_spec.2.2.2
  let t : ℕ → ℕ := fun i ↦ step1DefaultT (systematicCode (hkn i) (A i))
  have htk : ∀ i : ℕ, t i ≤ Module.finrank (ZMod 2) (C i) := fun i ↦ by
    simpa [t] using step1DefaultT_le_finrank (systematicCode (hkn i) (A i))
  have ht_d : ∀ i : ℕ,
      2 * t i ≤ (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ two_mul_step1DefaultT_le_hammingMinDist (systematicCode (hkn i) (A i))
  have ht_dd : ∀ i : ℕ,
      2 * t i ≤ ((systematicCode (hkn i) (A i)).euclideanDual :
        Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist :=
    fun i ↦ two_mul_step1DefaultT_le_dual_hammingMinDist (systematicCode (hkn i) (A i))
  let N : ℕ → ℕ := fun i ↦ 2 ^ p * (8 * (i + 3) - t i)
  let C₁ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)) := fun i ↦
    repPowTwoCode p (step1Code₁ (htk i) (hkn i) (A i))
  let C₂ : ∀ i : ℕ, LinearCode (ZMod 2) (Fin (N i)) := fun i ↦
    repPowTwoCode p (step1Code₂ (htk i) (hkn i) (A i))
  have hbounds : ∀ i : ℕ, (i + 3) / 4 ≤ t i ∧ t i ≤ 4 * (i + 3) := by
    intro i
    have hdim_i : Module.finrank (ZMod 2) (C i) = 4 * (i + 3) := (hC i).2.1
    have hdist_ge : (i + 3 : ℝ) / 2 ≤
        ((C i : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist : ℝ) := by
      have h16 := (hC i).2.2.2
      have hpos : (0 : ℝ) < (8 * (i + 3) : ℕ) := by positivity
      rw [le_div_iff₀ hpos] at h16
      push_cast at h16 ⊢
      linarith
    have hdist_nat : (i + 3) / 2 ≤
        (systematicCode (hkn i) (A i) : Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
      rw [hA_d i]
      have hcast : (((i + 3) / 2 : ℕ) : ℝ) ≤ (i + 3 : ℝ) / 2 := by
        simpa using
          (Nat.cast_div_le : (((i + 3) / 2 : ℕ) : ℝ) ≤ ((i + 3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
      exact_mod_cast hcast.trans hdist_ge
    have hdd_nat : (i + 3) / 2 ≤
        ((systematicCode (hkn i) (A i)).euclideanDual :
          Set (Fin (8 * (i + 3)) → ZMod 2)).hammingMinDist := by
      rw [hA_dd i, (hC i).1.isSelfDual.euclideanDual_eq, ← hA_d i]
      exact hdist_nat
    have hfin_eq : Module.finrank (ZMod 2) (systematicCode (hkn i) (A i)) = 4 * (i + 3) := by
      rw [finrank_systematicCode, hdim_i]
    refine ⟨?_, ?_⟩
    · dsimp only [t]; rw [step1DefaultT_def, hfin_eq]; omega
    · have h1 := htk i; omega
  have hN_ge : ∀ i : ℕ, 4 * (i + 3) ≤ N i := fun i ↦ by
    have ht_le := (hbounds i).2
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    dsimp only [N]
    calc 4 * (i + 3) = 1 * (4 * (i + 3)) := (one_mul _).symm
      _ ≤ 2 ^ p * (8 * (i + 3) - t i) := Nat.mul_le_mul h2p (by omega)
  have hN_tendsto : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono hN_ge ?_
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun i hi ↦ by omega⟩
  refine ⟨N, C₁, C₂, 1 / 64, 1 / (32 * (2 ^ l : ℝ)), by norm_num, by positivity,
    fun i ↦ repPowTwoCode_mono p (step1Code₂_le_step1Code₁ (htk i) (hkn i) (A i)),
    hN_tendsto, eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩⟩
  obtain ⟨hX_rem, hZ_rem⟩ := remark_13_stabilizers (htk i) (hkn i) p (A i) (ht_d i) (ht_dd i)
  have hdim_i : Module.finrank (ZMod 2) (C i) = 4 * (i + 3) := (hC i).2.1
  have ht_lo := (hbounds i).1
  have ht_hi := (hbounds i).2
  have h64 : 8 * (i + 3) ≤ 64 * t i := div_four_mul_64_le hi ht_lo
  have ht_pos : 0 < t i := by omega
  have ht_le_half : t i ≤ 2 * (i + 3) := by
    have hfin_eq : Module.finrank (ZMod 2) (systematicCode (hkn i) (A i)) = 4 * (i + 3) := by
      rw [finrank_systematicCode, hdim_i]
    dsimp only [t]
    rw [step1DefaultT_def, hfin_eq]
    omega
  have hk_sub : 0 < Module.finrank (ZMod 2) (C i) - t i := by omega
  have kn_sub : 0 < 8 * (i + 3) - t i := by omega
  let x₀ : Fin (8 * (i + 3) - t i) → ZMod 2 :=
    (step1Code₂GenMatrix (htk i) (hkn i) (A i)).row ⟨0, hk_sub⟩
  have hx₀_mem : x₀ ∈ step1Code₂ (htk i) (hkn i) (A i) := by
    rw [step1Code₂_def]; exact Matrix.row_mem_generatedBy _ _
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have h : step1Code₂GenMatrix (htk i) (hkn i) (A i) ⟨0, hk_sub⟩ ⟨0, kn_sub⟩ = 0 :=
      congrFun h0 ⟨0, kn_sub⟩
    rw [step1Code₂GenMatrix_apply_lt _ _ _ ⟨0, hk_sub⟩ hk_sub, Matrix.one_apply_eq] at h
    exact one_ne_zero h
  obtain ⟨hx_mem, hx_stab, _, hx_wt⟩ := hX_rem x₀ hx₀_mem
  have hx_wt_ge := (hx_wt hx₀_ne).1
  have hz_dim_pos : 0 < Module.finrank (ZMod 2)
    (step1Code₁ (htk i) (hkn i) (A i)).euclideanDual := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (step1Code₁ (htk i) (hkn i) (A i))
    have hA_div4 : (systematicCode (hkn i) (A i)).IsDivisible (2 ^ 2) :=
      (hsys i).choose_spec.choose_spec.1
    rw [finrank_step1Code₁ (htk i) (hkn i) le_rfl hA_div4, Fintype.card_fin] at hsum
    rw (occs := [1]) [hdim_i] at hsum
    omega
  have hz_ne_bot : (step1Code₁ (htk i) (hkn i) (A i)).euclideanDual ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hz_dim_pos
    omega
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := (Submodule.ne_bot_iff _).mp hz_ne_bot
  obtain ⟨hz_mem, hz_stab, _, hz_wt⟩ := hZ_rem z₀ hz₀_mem
  have hz_wt_ge := hz_wt hz₀_ne
  have hN_le : N i ≤ 2 ^ p * (8 * (i + 3)) := Nat.mul_le_mul_left (2 ^ p) (Nat.sub_le _ _)
  refine ⟨⟨repPowTwoVec p x₀, hx_mem, fun h0 ↦ hx₀_ne (repPowTwoVec_injective p
    (h0.trans (repPowTwoVec_zero p).symm)), hx_stab, ?_⟩,
    ⟨blockZeroEmbed p z₀, hz_mem, blockZeroEmbed_ne_zero p hz₀_ne, hz_stab, ?_⟩⟩
  · have hnat : N i ≤ 64 * hammingNorm (repPowTwoVec p x₀) := by
      calc N i ≤ 2 ^ p * (8 * (i + 3)) := hN_le
        _ ≤ 2 ^ p * (64 * t i) := Nat.mul_le_mul_left (2 ^ p) h64
        _ = 64 * (2 ^ p * t i) := by ring
        _ ≤ 64 * hammingNorm (repPowTwoVec p x₀) := Nat.mul_le_mul_left 64 hx_wt_ge
    have hreal : (N i : ℝ) ≤ 64 * (hammingNorm (repPowTwoVec p x₀) : ℝ) := by exact_mod_cast hnat
    linarith
  · have hp_succ : 2 * 2 ^ p = 2 ^ l := by
      dsimp only [p]
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hl]
    have hnat : N i ≤ 32 * 2 ^ l * hammingNorm (blockZeroEmbed p z₀) := by
      calc N i ≤ 2 ^ p * (8 * (i + 3)) := hN_le
        _ ≤ 2 ^ p * (64 * t i) := Nat.mul_le_mul_left (2 ^ p) h64
        _ = 32 * (2 * 2 ^ p) * t i := by ring
        _ = 32 * 2 ^ l * t i := by rw [hp_succ]
        _ ≤ 32 * 2 ^ l * hammingNorm (blockZeroEmbed p z₀) :=
          Nat.mul_le_mul_left (32 * 2 ^ l) hz_wt_ge
    have hreal : (N i : ℝ) ≤ (hammingNorm (blockZeroEmbed p z₀) : ℝ) * (32 * (2 ^ l : ℝ)) := by
      have h1 : (N i : ℝ) ≤ (32 * (2 ^ l : ℝ)) * (hammingNorm (blockZeroEmbed p z₀) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hpos32 : (0 : ℝ) < 32 * (2 ^ l : ℝ) := by positivity
    calc (1 / (32 * (2 ^ l : ℝ))) * (N i : ℝ)
        = (N i : ℝ) / (32 * (2 ^ l : ℝ)) := by ring
      _ ≤ (hammingNorm (blockZeroEmbed p z₀) : ℝ) := (div_le_iff₀ hpos32).mpr hreal

end Lemma8AndSharpAnalysis

end Papers.arxiv_2601_08568
