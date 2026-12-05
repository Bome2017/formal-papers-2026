module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17075.RealReflectionGroups
public import Papers.arxiv_2601_17075.ComplexImprimitive
public import Papers.arxiv_2601_17075.ComplexPrimitive
public import Papers.arxiv_2601_17075.QuaternionicDicyclic
public import Papers.arxiv_2601_17075.QuaternionicPolyhedral

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concluding Remarks, Cardinality Classification, and Mutually Unbiased Bases

Formalizes Section 6 ("Concluding remarks") of Shayne Waldron, *The quaternionic systems of
imprimitivity for the reflection groups of rank two* (`arXiv:2601.17075`):

## Main declarations

* `infinite_systems_of_smul_unit`: general criterion producing infinitely many quaternionic systems
  of imprimitivity from a continuous one-parameter family $\alpha u$ ($\alpha \in (-1, 1]$).
* `natCard_systems_grpT_L12_C2`, `natCard_systems_grpO_L14_1`, `natCard_systems_grpO_L20_C2`,
  `natCard_systems_grpI_L32_C2`, `infinite_systems_grpT_L12_1`, `infinite_systems_grpO_L18_1`,
  `infinite_systems_grpI_L30_1`, `natCard_systems_quatDicyclicGroup_n1n2`,
  `natCard_systems_quatDicyclicGroup_n1nhalf2`, `natCard_systems_quatDicyclicGroup_n2nhalf1`,
  `quatDicyclicGroup_more_than_one_system_imp_r_le_two`, `quatDicyclicGroup_card_spectrum`,
  `corollary_refsordertwocor`: **Corollary `refsordertwocor`** (necessity of $H \in \{1, C_2\}$,
  non-sufficiency examples, and exact count spectrum $\{1, 2, 3, 5, \infty\}$ with uniqueness of
  $G(2,1,1,2)$).
* `example_multisetsrealcomplex`: **Example `multisetsrealcomplex`** (unique real and complex
  collineation groups with multiple systems of imprimitivity, $D_4 = G(2,1,2)$ and $G(4,2,2)$,
  and absence of complex systems for $G_4, \dots, G_{22}$).
* `mubBasisVec`, `mubBasisVec_mutually_unbiased`, `example_KMUBexample`: **Example `KMUBexample`**
  (the 5 mutually unbiased orthonormal bases for $K = G(2,1,1,2)$ and 3 systems for $G(4,1,2,2)$).
* `dicyclic_to_complex_map_inj_fixed_n`, `dicyclic_to_complex_map_not_inj_varying_n`:
  analysis of the Final Example map $G(n,a,b,r) \mapsto G(\frac{2n}{a}, \frac{2n}{ar}, 2)$
  (injective for fixed $n$, non-injective across varying $n$).

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Section 6 (`\label{refsordertwocor}`,
    and Final Example).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2601_17075

/-! ### 1. Cardinalities and Corollary `refsordertwocor` -/

section CorollaryRefsOrderTwo

private lemma natCard_singleton_set {α : Type*} (a : α) :
    Nat.card ({x : α | x = a} : Set α) = 1 := by
  have h : ({x : α | x = a} : Set α) = {a} := rfl
  rw [h, Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma natCard_pair_set {α : Type*} {a b : α} (hab : a ≠ b) :
    Nat.card ({x : α | x = a ∨ x = b} : Set α) = 2 := by
  have h : ({x : α | x = a ∨ x = b} : Set α) = {a, b} := by ext x; simp
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair hab]

private lemma natCard_triple_set {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Nat.card ({x : α | x = a ∨ x = b ∨ x = c} : Set α) = 3 := by
  have h : ({x : α | x = a ∨ x = b ∨ x = c} : Set α) = {a, b, c} := by ext x; simp
  rw [h, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

private lemma orthSystem_quat_ne_of_unit {u : unitary ℍ[ℝ]} :
    orthSystem (0 : ℍ[ℝ]) ≠ orthSystem (u : ℍ[ℝ]) := by
  intro h
  have hu : Quaternion.normSq (u : ℍ[ℝ]) = 1 :=
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2
  have hc := (doublecountinprop_quat.2.2 0 (u : ℍ[ℝ]) (by simp) hu.le).mp h
  rcases hc with h0 | ⟨h0, _⟩
  · rw [h0, map_zero] at hu; norm_num at hu
  · simp at h0

private lemma orthSystem_quat_unit_ne_of_ne_pm {u v : unitary ℍ[ℝ]}
    (hne : (u : ℍ[ℝ]) ≠ (v : ℍ[ℝ])) (hne' : (u : ℍ[ℝ]) ≠ -(v : ℍ[ℝ])) :
    orthSystem (u : ℍ[ℝ]) ≠ orthSystem (v : ℍ[ℝ]) := by
  intro h
  have hu : Quaternion.normSq (u : ℍ[ℝ]) = 1 :=
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2
  have hv : Quaternion.normSq (v : ℍ[ℝ]) = 1 :=
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mp v.2
  rcases (doublecountinprop_quat.2.2 (u : ℍ[ℝ]) (v : ℍ[ℝ]) hu.le hv.le).mp h with heq | ⟨_, hneg⟩
  · exact hne heq.symm
  · exact hne' (by rw [hneg, neg_neg])

/-- If a subgroup $G \le \mathrm{GL}_2(\mathbb{H})$ admits a one-parameter family of systems of
imprimitivity `orthSystem (α • u)` for a unit quaternion `u` and all $\alpha \in (-1, 1]$, then
$G$ has infinitely many systems of imprimitivity. -/
theorem infinite_systems_of_smul_unit
    {G : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ} (u : unitary ℍ[ℝ])
    (h : ∀ α : ℝ, -1 < α → α ≤ 1 → IsImprimitivitySystem G (orthSystem (α • (u : ℍ[ℝ])))) :
    Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) | IsImprimitivitySystem G S} := by
  have hu : Quaternion.normSq (u : ℍ[ℝ]) = 1 :=
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2
  have hu0 : (u : ℍ[ℝ]) ≠ 0 := fun hz ↦ by rw [hz, map_zero] at hu; norm_num at hu
  let f : ℕ → Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) :=
    fun n ↦ orthSystem (((1 : ℝ) / ((n : ℝ) + 2)) • (u : ℍ[ℝ]))
  have hf_mem : ∀ n : ℕ, f n ∈ {S | IsImprimitivitySystem G S} := fun n ↦ by
    apply h
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    · have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_le_one (by positivity)).mpr (by linarith)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hm_lt1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hn_lt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hns_m : Quaternion.normSq (((1 : ℝ) / ((m : ℝ) + 2)) • (u : ℍ[ℝ])) < 1 := by
      rw [Quaternion.normSq_smul, hu, mul_one]; nlinarith
    have hns_n : Quaternion.normSq (((1 : ℝ) / ((n : ℝ) + 2)) • (u : ℍ[ℝ])) ≤ 1 := by
      rw [Quaternion.normSq_smul, hu, mul_one]; nlinarith
    rcases (doublecountinprop_quat.2.2 _ _ hns_m.le hns_n).mp hmn with heq | ⟨h1, _⟩
    · have hcoeff : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) :=
        smul_left_injective ℝ hu0 heq.symm
      have hm0 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
      have hcast : (m : ℝ) = (n : ℝ) := by
        field_simp [hm0, hn0] at hcoeff; linarith
      exact Nat.cast_injective hcast
    · linarith
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, C_2)$ has exactly $2$ systems of imprimitivity. -/
theorem natCard_systems_grpT_L12_C2 :
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem grpT_L12_C2 S} = 2 := by
  have heq : {S | IsImprimitivitySystem grpT_L12_C2 S} =
      {S | S = orthSystem (0 : ℍ[ℝ]) ∨ S = orthSystem (jkDiag : ℍ[ℝ])} := by
    ext S; exact isImprimitivitySystem_grpT_L12_C2_iff S
  rw [heq]; exact natCard_pair_set orthSystem_quat_ne_of_unit

/-- $G_{\mathcal{O}}(L_{14}^{\mathcal{O}}, 1)$ has exactly $2$ systems of imprimitivity. -/
theorem natCard_systems_grpO_L14_1 :
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem grpO_L14_1 S} = 2 := by
  have heq : {S | IsImprimitivitySystem grpO_L14_1 S} =
      {S | S = orthSystem (0 : ℍ[ℝ]) ∨ S = orthSystem (jkDiag : ℍ[ℝ])} := by
    ext S; exact isImprimitivitySystem_grpO_L14_1_iff S
  rw [heq]; exact natCard_pair_set orthSystem_quat_ne_of_unit

/-- $G_{\mathcal{O}}(L_{20}^{\mathcal{O}}, C_2)$ has exactly $2$ systems of imprimitivity. -/
theorem natCard_systems_grpO_L20_C2 :
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem grpO_L20_C2 S} = 2 := by
  have heq : {S | IsImprimitivitySystem grpO_L20_C2 S} =
      {S | S = orthSystem (0 : ℍ[ℝ]) ∨ S = orthSystem (jkDiag : ℍ[ℝ])} := by
    ext S; exact isImprimitivitySystem_grpO_L20_C2_iff S
  rw [heq]; exact natCard_pair_set orthSystem_quat_ne_of_unit

/-- $G_{\mathcal{I}}(L_{32}^{\mathcal{I}}, C_2)$ has exactly $2$ systems of imprimitivity. -/
theorem natCard_systems_grpI_L32_C2 :
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem grpI_L32_C2 S} = 2 := by
  have heq : {S | IsImprimitivitySystem grpI_L32_C2 S} =
      {S | S = orthSystem (0 : ℍ[ℝ]) ∨ S = orthSystem (icosGen3 : ℍ[ℝ])} := by
    ext S; exact isImprimitivitySystem_grpI_L32_C2_iff S
  rw [heq]; exact natCard_pair_set orthSystem_quat_ne_of_unit

/-- $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$ has infinitely many systems of imprimitivity. -/
theorem infinite_systems_grpT_L12_1 :
    Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem grpT_L12_1 S} :=
  infinite_systems_of_smul_unit jkDiag fun α h1 h2 ↦
    (isImprimitivitySystem_grpT_L12_1_iff _).mpr ⟨α, h1, h2, rfl⟩

/-- $G_{\mathcal{O}}(L_{18}^{\mathcal{O}}, 1)$ has infinitely many systems of imprimitivity. -/
theorem infinite_systems_grpO_L18_1 :
    Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem grpO_L18_1 S} :=
  infinite_systems_of_smul_unit jkDiag fun α h1 h2 ↦
    (isImprimitivitySystem_grpO_L18_1_iff _).mpr ⟨α, h1, h2, rfl⟩

/-- $G_{\mathcal{I}}(L_{30}^{\mathcal{I}}, 1)$ has infinitely many systems of imprimitivity. -/
theorem infinite_systems_grpI_L30_1 :
    Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem grpI_L30_1 S} :=
  infinite_systems_of_smul_unit icosGen3 fun α h1 h2 ↦
    (isImprimitivitySystem_grpI_L30_1_iff _).mpr ⟨α, h1, h2, rfl⟩

private lemma natCard_systems_zero_j_k
    {G : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ}
    (hiff : ∀ S, IsImprimitivitySystem G S ↔
      S = orthSystem (0 : ℍ[ℝ]) ∨
      S = orthSystem (Quaternion.unitJ : ℍ[ℝ]) ∨
      S = orthSystem (Quaternion.unitK : ℍ[ℝ])) :
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) | IsImprimitivitySystem G S} = 3 := by
  have heq : {S | IsImprimitivitySystem G S} =
      {S | S = orthSystem (0 : ℍ[ℝ]) ∨ S = orthSystem (Quaternion.unitJ : ℍ[ℝ]) ∨
        S = orthSystem (Quaternion.unitK : ℍ[ℝ])} := by
    ext S; exact hiff S
  rw [heq]
  exact natCard_triple_set orthSystem_quat_ne_of_unit orthSystem_quat_ne_of_unit
    (orthSystem_quat_unit_ne_of_ne_pm
      (fun h ↦ by have := congrArg QuaternionAlgebra.imJ h; simp at this)
      (fun h ↦ by have := congrArg QuaternionAlgebra.imJ h; simp at this))

/-- First 3-system infinite family: $G(n, 1, n, 2)$ for odd $n \ge 3$ has exactly $3$ systems of
imprimitivity. -/
theorem natCard_systems_quatDicyclicGroup_n1n2 {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem (quatDicyclicGroup n 1 n 2) S} = 3 := by
  have hmem : (1, n, 2) ∈ lambdaIndexSet n := by
    rw [mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]
    refine ⟨⟨le_rfl, by omega, le_rfl, one_dvd n, dvd_refl n, Nat.coprime_one_left n⟩,
      Or.inr ⟨by simpa using hodd, ?_⟩⟩
    rw [one_mul, Nat.mul_div_cancel 2 (by omega)]
  refine natCard_systems_zero_j_k fun S ↦ ?_
  rw [quatDicyclicGroup_systems_iff (by omega) hmem S]
  have hne2 : n ≠ 2 := by omega
  constructor
  · rintro (rfl | ⟨hjk, _⟩ | ⟨_, h2⟩ | ⟨_, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr hjk
    · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h hne2
    · exact absurd h1.2.2 (by norm_num)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl ⟨hodd, rfl, rfl, rfl⟩)⟩)
    · exact Or.inr (Or.inl ⟨Or.inr rfl, Or.inr (Or.inl ⟨hodd, rfl, rfl, rfl⟩)⟩)

/-- Second 3-system infinite family: $G(n, 1, n/2, 2)$ for even $n \ge 4$ has exactly $3$ systems
of imprimitivity. -/
theorem natCard_systems_quatDicyclicGroup_n1nhalf2 {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem (quatDicyclicGroup n 1 (n / 2) 2) S} = 3 := by
  obtain ⟨k, rfl⟩ := heven
  have hk2 : 2 ≤ k := by omega
  have hhalf : (k + k) / 2 = k := by omega
  have hmem : (1, (k + k) / 2, 2) ∈ lambdaIndexSet (k + k) := by
    rw [hhalf, mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]
    refine ⟨⟨le_rfl, by omega, by omega, one_dvd _, ⟨2, by ring⟩, Nat.coprime_one_left _⟩,
      Or.inl ?_⟩
    rw [one_mul, show k + k = 2 * k by ring, Nat.mul_div_cancel 2 (by omega)]
  refine natCard_systems_zero_j_k fun S ↦ ?_
  rw [quatDicyclicGroup_systems_iff (by omega) hmem S]
  constructor
  · rintro (rfl | ⟨hjk, _⟩ | ⟨_, h2⟩ | ⟨_, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr hjk
    · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · exact absurd h1.2.2 (by norm_num)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨⟨k, rfl⟩, rfl, rfl, rfl⟩))⟩)
    · exact Or.inr (Or.inl ⟨Or.inr rfl, Or.inr (Or.inr (Or.inl ⟨⟨k, rfl⟩, rfl, rfl, rfl⟩))⟩)

/-- Third 3-system infinite family: $G(n, 2, n/2, 1)$ for even $n \ge 6$ with $n/2$ odd has
exactly $3$ systems of imprimitivity. -/
theorem natCard_systems_quatDicyclicGroup_n2nhalf1 {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hodd_half : Odd (n / 2)) :
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem (quatDicyclicGroup n 2 (n / 2) 1) S} = 3 := by
  obtain ⟨k, rfl⟩ := heven
  have hhalf : (k + k) / 2 = k := by omega
  rw [hhalf] at hodd_half
  have hcop : Nat.Coprime 2 k := by
    rcases hodd_half with ⟨m, rfl⟩
    rw [Nat.coprime_two_left]; exact ⟨m, by omega⟩
  have hmem : (2, (k + k) / 2, 1) ∈ lambdaIndexSet (k + k) := by
    rw [hhalf, mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]
    refine ⟨⟨by omega, by omega, by omega, ⟨k, by ring⟩, ⟨2, by ring⟩, hcop⟩, Or.inl ?_⟩
    rw [show k + k = 2 * k by ring, Nat.div_self (by omega)]
  refine natCard_systems_zero_j_k fun S ↦ ?_
  rw [quatDicyclicGroup_systems_iff (by omega) hmem S]
  constructor
  · rintro (rfl | ⟨hjk, _⟩ | ⟨_, h2⟩ | ⟨_, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr hjk
    · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · exact absurd h1.1 (by norm_num)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨Or.inl rfl,
        Or.inr (Or.inr (Or.inr ⟨⟨k, rfl⟩, by rwa [hhalf], rfl, rfl, rfl⟩))⟩)
    · exact Or.inr (Or.inl ⟨Or.inr rfl,
        Or.inr (Or.inr (Or.inr ⟨⟨k, rfl⟩, by rwa [hhalf], rfl, rfl, rfl⟩))⟩)

/-- Necessity of $r \in \{1, 2\}$ (i.e., $H \in \{1, C_2\}$) for a dicyclic reflection group
$G(n, a, b, r)$ to have more than one system of imprimitivity. -/
theorem quatDicyclicGroup_more_than_one_system_imp_r_le_two {n a b r : ℕ} (hn : 2 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n) {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))}
    (hS : IsImprimitivitySystem (quatDicyclicGroup n a b r) S)
    (hne : S ≠ orthSystem (0 : ℍ[ℝ])) :
    r = 1 ∨ r = 2 := by
  rcases (quatDicyclicGroup_systems_iff hn hmem S).mp hS with
    h0 | ⟨_, hcases⟩ | ⟨_, hcases⟩ | ⟨_, _, _, hr⟩
  · exact absurd h0 hne
  · rcases hcases with ⟨_, _, hr⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, _, _, hr⟩
    · exact Or.inl hr
    · exact Or.inr hr
    · exact Or.inr hr
    · exact Or.inl hr
  · rcases hcases with ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩
    · exact Or.inl hr
    · exact Or.inr hr
  · exact Or.inl hr

/-- Uniqueness of $G(2, 1, 1, 2)$ among all genuine quaternionic dicyclic groups
$[n, a, b, r] \in \Lambda_n^*$: its system count is $1$, $3$, or $5$, and equals $5$ if and only
if $(n, a, b, r) = (2, 1, 1, 2)$. -/
theorem quatDicyclicGroup_card_spectrum {n a b r : ℕ} (hn : 2 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n) (hnot_complex : ¬ (a = 1 ∧ b = n ∧ r = 1)) :
    (Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
        IsImprimitivitySystem (quatDicyclicGroup n a b r) S} = 5 ∧
      n = 2 ∧ a = 1 ∧ b = 1 ∧ r = 2) ∨
    (Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
        IsImprimitivitySystem (quatDicyclicGroup n a b r) S} = 3 ∧
      ((Odd n ∧ a = 1 ∧ b = n ∧ r = 2) ∨
        (Even n ∧ 4 ≤ n ∧ a = 1 ∧ b = n / 2 ∧ r = 2) ∨
        (Even n ∧ Odd (n / 2) ∧ a = 2 ∧ b = n / 2 ∧ r = 1))) ∨
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
        IsImprimitivitySystem (quatDicyclicGroup n a b r) S} = 1 := by
  by_cases h5 : n = 2 ∧ a = 1 ∧ b = 1 ∧ r = 2
  · rcases h5 with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inl ⟨natCard_quatDicyclicGroup_2112_systems, rfl, rfl, rfl, rfl⟩
  by_cases h3a : Odd n ∧ a = 1 ∧ b = n ∧ r = 2
  · rcases h3a with ⟨hodd, rfl, hb, rfl⟩
    subst b
    have hn3 : 3 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
    exact Or.inr (Or.inl ⟨natCard_systems_quatDicyclicGroup_n1n2 hn3 hodd,
      Or.inl ⟨hodd, rfl, rfl, rfl⟩⟩)
  by_cases h3b : Even n ∧ a = 1 ∧ b = n / 2 ∧ r = 2
  · rcases h3b with ⟨heven, rfl, rfl, rfl⟩
    have hn4 : 4 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; exact h5 ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inl ⟨natCard_systems_quatDicyclicGroup_n1nhalf2 hn4 heven,
      Or.inr (Or.inl ⟨heven, hn4, rfl, rfl, rfl⟩)⟩)
  by_cases h3c : Even n ∧ Odd (n / 2) ∧ a = 2 ∧ b = n / 2 ∧ r = 1
  · rcases h3c with ⟨heven, hodd_half, rfl, rfl, rfl⟩
    have hab := (mem_lambdaIndexSet_iff.mp hmem).1
    have hle := (mem_omegaIndexSet_iff.mp hab).2.1
    have hn6 : 6 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      have hhk : (k + k) / 2 = k := by omega
      rw [hhk] at hle hodd_half
      rcases hodd_half with ⟨m, rfl⟩; omega
    exact Or.inr (Or.inl ⟨natCard_systems_quatDicyclicGroup_n2nhalf1 hn6 heven hodd_half,
      Or.inr (Or.inr ⟨heven, hodd_half, rfl, rfl, rfl⟩)⟩)
  · right; right
    have heq : {S | IsImprimitivitySystem (quatDicyclicGroup n a b r) S} =
        {S | S = orthSystem (0 : ℍ[ℝ])} := by
      ext S
      simp only [Set.mem_ofPred_eq]
      rw [quatDicyclicGroup_systems_iff hn hmem S]
      constructor
      · rintro (rfl | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩)
        · rfl
        · rcases hc with h | h | h | h
          · exact absurd h hnot_complex
          · exact absurd h h3a
          · exact absurd h h3b
          · exact absurd h h3c
        · rcases hc with ⟨hn2, ha1, hb2, hr1⟩ | h
          · exact absurd ⟨ha1, hn2 ▸ hb2, hr1⟩ hnot_complex
          · exact absurd h h5
        · exact absurd hc hnot_complex
      · rintro rfl; exact Or.inl rfl
    rw [heq]; exact natCard_singleton_set _

/-- **Corollary `refsordertwocor`** (lines 2279–2295): Summary of the necessity of
$H \in \{1, C_2\}$ across all imprimitive quaternionic reflection groups (dicyclic $G(n,a,b,r)$,
full/half dicyclic, and all polyhedral groups with $H \notin \{1, C_2\}$), the four non-sufficiency
witnesses ($G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, 1)$, $G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, C_2)$,
$G(12, 3, 4, 1)$, $G(12, 2, 3, 2)$), and the exact cardinality spectrum $\{1, 2, 3, 5, \infty\}$
across all imprimitive quaternionic reflection groups. -/
theorem corollary_refsordertwocor :
    ((∀ n a b r, 2 ≤ n → (a, b, r) ∈ lambdaIndexSet n →
        (∃ S, IsImprimitivitySystem (quatDicyclicGroup n a b r) S ∧ S ≠ orthSystem (0 : ℍ[ℝ])) →
        r = 1 ∨ r = 2) ∧
      (∀ n, Nat.card {S | IsImprimitivitySystem (quatDicyclicFullGroup n) S} = 1) ∧
      (∀ n, Nat.card {S | IsImprimitivitySystem (quatDicyclicHalfGroup n) S} = 1) ∧
      Nat.card {S | IsImprimitivitySystem grpT_TT S} = 1 ∧
      Nat.card {S | IsImprimitivitySystem grpT_TQ8 S} = 1 ∧
      Nat.card {S | IsImprimitivitySystem grpO_OO S} = 1 ∧
      Nat.card {S | IsImprimitivitySystem grpO_OT S} = 1 ∧
      Nat.card {S | IsImprimitivitySystem grpO_L32_Q8 S} = 1 ∧
      Nat.card {S | IsImprimitivitySystem grpI_II S} = 1) ∧
    (Nat.card {S | IsImprimitivitySystem grpI_L20_1 S} = 1 ∧
      Nat.card {S | IsImprimitivitySystem grpI_L20_C2 S} = 1 ∧
      Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 12 3 4 1) S} = 1 ∧
      Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 12 2 3 2) S} = 1) ∧
    (Nat.card {S | IsImprimitivitySystem grpT_L12_C2 S} = 2 ∧
      Nat.card {S | IsImprimitivitySystem grpO_L14_1 S} = 2 ∧
      AreConjugate ℍ[ℝ] grpO_L14_1 grpT_L12_C2 ∧
      Nat.card {S | IsImprimitivitySystem grpO_L20_C2 S} = 2 ∧
      Nat.card {S | IsImprimitivitySystem grpI_L32_C2 S} = 2) ∧
    ((∀ n ≥ 3, Odd n →
        Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup n 1 n 2) S} = 3) ∧
      (∀ n ≥ 4, Even n →
        Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup n 1 (n / 2) 2) S} = 3) ∧
      (∀ n ≥ 6, Even n → Odd (n / 2) →
        Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup n 2 (n / 2) 1) S} = 3)) ∧
    Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2) S} = 5 ∧
    (Set.Infinite {S | IsImprimitivitySystem grpT_L12_1 S} ∧
      Set.Infinite {S | IsImprimitivitySystem grpO_L18_1 S} ∧
      Set.Infinite {S | IsImprimitivitySystem grpI_L30_1 S} ∧
      AreConjugate ℍ[ℝ] groupG12Q grpT_L12_1 ∧
      AreConjugate ℍ[ℝ] groupG13Q grpO_L18_1 ∧
      AreConjugate ℍ[ℝ] groupG22Q grpI_L30_1) := by
  have h1 (G : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ)
      (hiff : ∀ S, IsImprimitivitySystem G S ↔ S = orthSystem (0 : ℍ[ℝ])) :
      Nat.card {S | IsImprimitivitySystem G S} = 1 := by
    have heq : {S | IsImprimitivitySystem G S} = {S | S = orthSystem (0 : ℍ[ℝ])} := by
      ext S; exact hiff S
    rw [heq]; exact natCard_singleton_set _
  refine ⟨⟨fun _ _ _ _ hn hm ⟨_, hS, hne⟩ ↦
        quatDicyclicGroup_more_than_one_system_imp_r_le_two hn hm hS hne,
      fun _ ↦ h1 _ quatDicyclicFullGroup_systems_iff,
      fun _ ↦ h1 _ quatDicyclicHalfGroup_systems_iff,
      h1 _ isImprimitivitySystem_grpT_TT_iff,
      h1 _ isImprimitivitySystem_grpT_TQ8_iff,
      h1 _ isImprimitivitySystem_grpO_OO_iff,
      h1 _ isImprimitivitySystem_grpO_OT_iff,
      h1 _ isImprimitivitySystem_grpO_L32_Q8_iff,
      h1 _ isImprimitivitySystem_grpI_II_iff⟩,
    ⟨h1 _ isImprimitivitySystem_grpI_L20_1_iff, h1 _ isImprimitivitySystem_grpI_L20_C2_iff,
      h1 _ quatDicyclicGroup_12_3_4_1_systems_iff, h1 _ quatDicyclicGroup_12_2_3_2_systems_iff⟩,
    ⟨natCard_systems_grpT_L12_C2, natCard_systems_grpO_L14_1, areConjugate_grpO_L14_1_grpT_L12_C2,
      natCard_systems_grpO_L20_C2, natCard_systems_grpI_L32_C2⟩,
    ⟨fun _ hn ho ↦ natCard_systems_quatDicyclicGroup_n1n2 hn ho,
      fun _ hn he ↦ natCard_systems_quatDicyclicGroup_n1nhalf2 hn he,
      fun _ hn he ho ↦ natCard_systems_quatDicyclicGroup_n2nhalf1 hn he ho⟩,
    natCard_quatDicyclicGroup_2112_systems,
    ⟨infinite_systems_grpT_L12_1, infinite_systems_grpO_L18_1, infinite_systems_grpI_L30_1,
      areConjugate_groupG12Q_grpT_L12_1, areConjugate_groupG13Q_grpO_L18_1,
      areConjugate_groupG22Q_grpI_L30_1⟩⟩

end CorollaryRefsOrderTwo

/-! ### 2. Examples `multisetsrealcomplex` and `KMUBexample` -/

section ExamplesRealComplexMUB

/-- **Example `multisetsrealcomplex`** (lines 2326–2332):
1. Over $\mathbb{R}$, $D_4 = G(2,1,2)$ is the unique irreducible real reflection group ($n \ge 3$)
   with multiple real systems of imprimitivity, having exactly $2$ systems: `(1, 0)` and `(1, 1)`.
2. Over $\mathbb{C}$, among all imprimitive complex reflection groups $G(n, p, 2)$ ($n \ge 3$,
   $p \mid n$), only $G(4, 2, 2)$ and $G(4, 4, 2)$ (which share the same collineation group) have
   multiple complex systems of imprimitivity, each having exactly $3$ systems: `(1, 0)`, `(1, 1)`,
   and `(1, i)`; and every primitive complex reflection group $G_4, \dots, G_{22}$ has none. -/
theorem example_multisetsrealcomplex :
    (Nat.card {S : Set (Submodule ℝᵐᵒᵖ (Fin 2 → ℝ)) |
        IsImprimitivitySystem (dihedralGroupReal 4) S} = 2 ∧
      ∀ n ≥ 3, n ≠ 4 → ¬ ∃ S, IsImprimitivitySystem (dihedralGroupReal n) S) ∧
    (Nat.card {S : Set (Submodule ℂᵐᵒᵖ (Fin 2 → ℂ)) |
        IsImprimitivitySystem (complexImprimitiveGroupC 4 2) S} = 3 ∧
      Nat.card {S : Set (Submodule ℂᵐᵒᵖ (Fin 2 → ℂ)) |
        IsImprimitivitySystem (complexImprimitiveGroupC 4 4) S} = 3 ∧
      ∀ n p, 3 ≤ n → p ∣ n → ¬ (n = 4 ∧ (p = 4 ∨ p = 2)) →
        Nat.card {S : Set (Submodule ℂᵐᵒᵖ (Fin 2 → ℂ)) |
          IsImprimitivitySystem (complexImprimitiveGroupC n p) S} = 1) ∧
    (∀ G ∈ ([groupG4C, groupG5C, groupG6C, groupG7C, groupG8C, groupG9C, groupG10C, groupG11C,
        groupG12C, groupG13C, groupG14C, groupG15C, groupG16C, groupG17C, groupG18C, groupG19C,
        groupG20C, groupG21C, groupG22C] : List (Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ)),
      ¬ ∃ S, IsImprimitivitySystem G S) := by
  have hreal4 : Nat.card {S : Set (Submodule ℝᵐᵒᵖ (Fin 2 → ℝ)) |
      IsImprimitivitySystem (dihedralGroupReal 4) S} = 2 := by
    have heq : {S | IsImprimitivitySystem (dihedralGroupReal 4) S} =
        {S | S = orthSystem (0 : ℝ) ∨ S = orthSystem (1 : ℝ)} := by
      ext S; simpa using realreflectsystems_real (n := 4) (by norm_num) S
    rw [heq]
    refine natCard_pair_set fun h ↦ ?_
    have hc := (doublecountinprop_real.2.2 0 1 (by norm_num) (by norm_num)).mp h
    rcases hc with h0 | ⟨h0, _⟩ <;> norm_num at h0
  have hreal_other : ∀ n ≥ 3, n ≠ 4 → ¬ ∃ S, IsImprimitivitySystem (dihedralGroupReal n) S := by
    rintro n hn hne ⟨S, hS⟩
    exact hne ((realreflectsystems_real hn S).mp hS).1
  have hne01C : orthSystem (0 : ℂ) ≠ orthSystem (1 : ℂ) := by
    intro h
    rcases (doublecountinprop_complex.2.2 0 1 (by simp) (by simp)).mp h with h0 | ⟨h0, _⟩
    · exact zero_ne_one h0.symm
    · simp at h0
  have hne0IC : orthSystem (0 : ℂ) ≠ orthSystem Complex.I := by
    intro h
    rcases (doublecountinprop_complex.2.2 0 Complex.I (by simp) (by simp)).mp h with h0 | ⟨h0, _⟩
    · exact Complex.I_ne_zero h0
    · simp at h0
  have hne1IC : orthSystem (1 : ℂ) ≠ orthSystem Complex.I := by
    intro h
    rcases (doublecountinprop_complex.2.2 1 Complex.I (by simp) (by simp)).mp h with h1 | ⟨_, h2⟩
    · have := congrArg Complex.re h1; simp at this
    · have := congrArg Complex.re h2; simp at this
  have hC42 : Nat.card {S | IsImprimitivitySystem (complexImprimitiveGroupC 4 2) S} = 3 := by
    have heq : {S | IsImprimitivitySystem (complexImprimitiveGroupC 4 2) S} =
        {S | S = orthSystem (0 : ℂ) ∨ S = orthSystem (1 : ℂ) ∨ S = orthSystem Complex.I} := by
      ext S; simpa using imprimiitivecomplexsys_complex (n := 4) (p := 2) (by norm_num)
        (by norm_num) S
    rw [heq]; exact natCard_triple_set hne01C hne0IC hne1IC
  have hC44 : Nat.card {S | IsImprimitivitySystem (complexImprimitiveGroupC 4 4) S} = 3 := by
    have heq : {S | IsImprimitivitySystem (complexImprimitiveGroupC 4 4) S} =
        {S | S = orthSystem (0 : ℂ) ∨ S = orthSystem (1 : ℂ) ∨ S = orthSystem Complex.I} := by
      ext S; simpa using imprimiitivecomplexsys_complex (n := 4) (p := 4) (by norm_num)
        (by norm_num) S
    rw [heq]; exact natCard_triple_set hne01C hne0IC hne1IC
  have hC_other : ∀ n p, 3 ≤ n → p ∣ n → ¬ (n = 4 ∧ (p = 4 ∨ p = 2)) →
      Nat.card {S | IsImprimitivitySystem (complexImprimitiveGroupC n p) S} = 1 := by
    intro n p hn hp hnot
    have heq : {S | IsImprimitivitySystem (complexImprimitiveGroupC n p) S} =
        {S | S = orthSystem (0 : ℂ)} := by
      ext S
      simp only [Set.mem_ofPred_eq]
      rw [imprimiitivecomplexsys_complex hn hp S]
      constructor
      · rintro (rfl | ⟨hn4, hp42, _⟩)
        · rfl
        · exact absurd ⟨hn4, hp42⟩ hnot
      · rintro rfl; exact Or.inl rfl
    rw [heq]; exact natCard_singleton_set _
  have hC_prim : ∀ G ∈ ([groupG4C, groupG5C, groupG6C, groupG7C, groupG8C, groupG9C, groupG10C,
      groupG11C, groupG12C, groupG13C, groupG14C, groupG15C, groupG16C, groupG17C, groupG18C,
      groupG19C, groupG20C, groupG21C, groupG22C] : List (Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ)),
      ¬ ∃ S, IsImprimitivitySystem G S := by
    intro G hG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_complex_imprimitivitySystem_groupG4C
    · exact no_complex_imprimitivitySystem_groupG5C
    · exact no_complex_imprimitivitySystem_groupG6C
    · exact no_complex_imprimitivitySystem_groupG7C
    · exact no_complex_imprimitivitySystem_groupG8C
    · exact no_complex_imprimitivitySystem_groupG9C
    · exact no_complex_imprimitivitySystem_groupG10C
    · exact no_complex_imprimitivitySystem_groupG11C
    · exact no_complex_imprimitivitySystem_groupG12C
    · exact no_complex_imprimitivitySystem_groupG13C
    · exact no_complex_imprimitivitySystem_groupG14C
    · exact no_complex_imprimitivitySystem_groupG15C
    · exact no_complex_imprimitivitySystem_groupG16C
    · exact no_complex_imprimitivitySystem_groupG17C
    · exact no_complex_imprimitivitySystem_groupG18C
    · exact no_complex_imprimitivitySystem_groupG19C
    · exact no_complex_imprimitivitySystem_groupG20C
    · exact no_complex_imprimitivitySystem_groupG21C
    · exact no_complex_imprimitivitySystem_groupG22C
  exact ⟨⟨hreal4, hreal_other⟩, ⟨hC42, hC44, hC_other⟩, hC_prim⟩

/-- The 5 orthonormal bases of **Example `KMUBexample`** (lines 2349–2356), indexed by `b : Fin 5`
(`0`: standard basis, `1`: $1$, `2`: $i$, `3`: $j$, `4`: $k$) and `s : Fin 2` (the two vectors
of each basis). -/
noncomputable def mubBasisVec (b : Fin 5) (s : Fin 2) : Fin 2 → ℍ[ℝ] :=
  match b, s with
  | 0, 0 => ![1, 0]
  | 0, 1 => ![0, 1]
  | 1, 0 => ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]), ((1 * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * 1]
  | 1, 1 => ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]), (((-1) * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * 1]
  | 2, 0 => ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]),
      ((1 * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (Quaternion.unitI : ℍ[ℝ])]
  | 2, 1 => ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]),
      (((-1) * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (Quaternion.unitI : ℍ[ℝ])]
  | 3, 0 => ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]),
      ((1 * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (Quaternion.unitJ : ℍ[ℝ])]
  | 3, 1 => ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]),
      (((-1) * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (Quaternion.unitJ : ℍ[ℝ])]
  | 4, 0 => ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]),
      ((1 * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (Quaternion.unitK : ℍ[ℝ])]
  | 4, 1 => ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]),
      (((-1) * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (Quaternion.unitK : ℍ[ℝ])]

private noncomputable def mubVec (ε : ℝ) (q : ℍ[ℝ]) : Fin 2 → ℍ[ℝ] :=
  ![(((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]), ((ε * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * q]

private def mubUnit : Fin 4 → ℍ[ℝ]
  | 0 => 1
  | 1 => Quaternion.unitI
  | 2 => Quaternion.unitJ
  | 3 => Quaternion.unitK

private lemma fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ b : Fin 5, P b
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

private lemma inv_sqrt2_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simpa [sq] using h

private lemma coe_mul_comm_quat (r : ℝ) (q : ℍ[ℝ]) : (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) := by
  ext <;> simp [mul_comm]

private lemma quatInner_mubVec (ε₁ ε₂ : ℝ) (q₁ q₂ : ℍ[ℝ]) :
    quatInner (mubVec ε₁ q₁) (mubVec ε₂ q₂) =
      (((1 / 2 : ℝ) : ℍ[ℝ]) * (1 + ((ε₁ * ε₂ : ℝ) : ℍ[ℝ]) * (star q₁ * q₂))) := by
  rw [quatInner_apply]
  simp only [mubVec, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, Quaternion.star_coe]
  have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) =
      ((1 / 2 : ℝ) : ℍ[ℝ]) := by
    rw [← Quaternion.coe_mul, inv_sqrt2_mul_self]
  have h2 : star q₁ * ((ε₁ * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) *
      (((ε₂ * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * q₂) =
      ((1 / 2 : ℝ) : ℍ[ℝ]) * (((ε₁ * ε₂ : ℝ) : ℍ[ℝ]) * (star q₁ * q₂)) := by
    rw [← coe_mul_comm_quat (ε₁ * (Real.sqrt 2)⁻¹) (star q₁), mul_assoc,
      ← mul_assoc (star q₁), ← coe_mul_comm_quat (ε₂ * (Real.sqrt 2)⁻¹) (star q₁),
      ← mul_assoc (((ε₁ * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ])),
      ← mul_assoc (((ε₁ * (Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ])), ← Quaternion.coe_mul]
    have hsc : ε₁ * (Real.sqrt 2)⁻¹ * (ε₂ * (Real.sqrt 2)⁻¹) = (1 / 2) * (ε₁ * ε₂) := by
      calc ε₁ * (Real.sqrt 2)⁻¹ * (ε₂ * (Real.sqrt 2)⁻¹)
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (ε₁ * ε₂) := by ring
        _ = (1 / 2) * (ε₁ * ε₂) := by rw [inv_sqrt2_mul_self]
    rw [hsc, Quaternion.coe_mul, mul_assoc, mul_assoc]
  rw [hhalf, h2, mul_add, mul_one]

private lemma mubUnit_normSq (i : Fin 4) : Quaternion.normSq (mubUnit i) = 1 := by
  fin_cases i <;> simp [mubUnit, Quaternion.normSq_def']

private lemma mubUnit_star_mul_self (i : Fin 4) : star (mubUnit i) * mubUnit i = 1 := by
  rw [Quaternion.star_mul_self, mubUnit_normSq, Quaternion.coe_one]

private lemma mubUnit_re_star_mul_eq_zero {i j : Fin 4} (hij : i ≠ j) :
    (star (mubUnit i) * mubUnit j).re = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [mubUnit]

private lemma mubBasisVec_norm_one (b : Fin 5) (s : Fin 2) :
    quatInner (mubBasisVec b s) (mubBasisVec b s) = 1 := by
  have hgen (ε : ℝ) (hε : ε * ε = 1) (i : Fin 4) :
      quatInner (mubVec ε (mubUnit i)) (mubVec ε (mubUnit i)) = 1 := by
    rw [quatInner_mubVec, hε, mubUnit_star_mul_self, Quaternion.coe_one, mul_one]
    ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] <;>
      norm_num
  match b, s with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [mubBasisVec, quatInner_apply]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [mubBasisVec, quatInner_apply]
  | ⟨1, _⟩, ⟨0, _⟩ => exact hgen 1 (by norm_num) 0
  | ⟨1, _⟩, ⟨1, _⟩ => exact hgen (-1) (by norm_num) 0
  | ⟨2, _⟩, ⟨0, _⟩ => exact hgen 1 (by norm_num) 1
  | ⟨2, _⟩, ⟨1, _⟩ => exact hgen (-1) (by norm_num) 1
  | ⟨3, _⟩, ⟨0, _⟩ => exact hgen 1 (by norm_num) 2
  | ⟨3, _⟩, ⟨1, _⟩ => exact hgen (-1) (by norm_num) 2
  | ⟨4, _⟩, ⟨0, _⟩ => exact hgen 1 (by norm_num) 3
  | ⟨4, _⟩, ⟨1, _⟩ => exact hgen (-1) (by norm_num) 3

private lemma mubBasisVec_orth (b : Fin 5) :
    quatInner (mubBasisVec b 0) (mubBasisVec b 1) = 0 := by
  have hgen (i : Fin 4) : quatInner (mubVec 1 (mubUnit i)) (mubVec (-1) (mubUnit i)) = 0 := by
    rw [quatInner_mubVec, mubUnit_star_mul_self, mul_one]
    ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
        Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] <;>
      norm_num
  match b with
  | ⟨0, _⟩ => simp [mubBasisVec, quatInner_apply]
  | ⟨1, _⟩ => exact hgen 0
  | ⟨2, _⟩ => exact hgen 1
  | ⟨3, _⟩ => exact hgen 2
  | ⟨4, _⟩ => exact hgen 3

private lemma normSq_mubVec_mubVec {ε₁ ε₂ : ℝ} (hε₁ : ε₁ * ε₁ = 1) (hε₂ : ε₂ * ε₂ = 1)
    {i j : Fin 4} (hij : i ≠ j) :
    Quaternion.normSq (quatInner (mubVec ε₁ (mubUnit i)) (mubVec ε₂ (mubUnit j))) = 1 / 2 := by
  rw [quatInner_mubVec, map_mul, Quaternion.normSq_coe]
  set w : ℍ[ℝ] := star (mubUnit i) * mubUnit j
  have hw_re : w.re = 0 := mubUnit_re_star_mul_eq_zero hij
  have hw_ns : Quaternion.normSq w = 1 := by simp [w, mubUnit_normSq]
  have hsum_ns : Quaternion.normSq (1 + ((ε₁ * ε₂ : ℝ) : ℍ[ℝ]) * w) = 2 := by
    rw [Quaternion.normSq_def'] at hw_ns ⊢
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
      hw_re, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hw_ns ⊢
    have hε : (ε₁ * ε₂) * (ε₁ * ε₂) = 1 := by
      calc (ε₁ * ε₂) * (ε₁ * ε₂) = (ε₁ * ε₁) * (ε₂ * ε₂) := by ring
        _ = 1 := by rw [hε₁, hε₂, mul_one]
    nlinarith
  rw [hsum_ns]; norm_num

private lemma normSq_std_mubVec (s₀ : Fin 2) {ε : ℝ} (hε : ε * ε = 1) (i : Fin 4) :
    Quaternion.normSq (quatInner (mubBasisVec 0 s₀) (mubVec ε (mubUnit i))) = 1 / 2 := by
  match s₀ with
  | ⟨0, _⟩ =>
    simp only [mubBasisVec, mubVec, quatInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, one_mul, star_zero, zero_mul, add_zero, Quaternion.normSq_coe]
    rw [sq, inv_sqrt2_mul_self]
  | ⟨1, _⟩ =>
    simp only [mubBasisVec, mubVec, quatInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, zero_mul, star_one, one_mul, zero_add, map_mul, Quaternion.normSq_coe,
      mubUnit_normSq, mul_one]
    have hsc : (ε * (Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
      calc (ε * (Real.sqrt 2)⁻¹) ^ 2 = (ε * ε) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
        _ = 1 / 2 := by rw [hε, inv_sqrt2_mul_self, one_mul]
    rw [hsc]

private lemma normSq_mubVec_std (s₀ : Fin 2) {ε : ℝ} (hε : ε * ε = 1) (i : Fin 4) :
    Quaternion.normSq (quatInner (mubVec ε (mubUnit i)) (mubBasisVec 0 s₀)) = 1 / 2 := by
  have hconj : quatInner (mubVec ε (mubUnit i)) (mubBasisVec 0 s₀) =
      star (quatInner (mubBasisVec 0 s₀) (mubVec ε (mubUnit i))) := by
    simp only [quatInner_apply, star_add, star_mul, star_star]
  rw [hconj, Quaternion.normSq_star]
  exact normSq_std_mubVec s₀ hε i

/-- Every pair of basis vectors from two distinct bases among the 5 systems of $K = G(2,1,1,2)$
satisfies $|\langle v, w \rangle|^2 = \frac{1}{2}$, i.e., the 5 bases are mutually unbiased. -/
theorem mubBasisVec_mutually_unbiased {b₁ b₂ : Fin 5} (hb : b₁ ≠ b₂) (s₁ s₂ : Fin 2) :
    Quaternion.normSq (quatInner (mubBasisVec b₁ s₁) (mubBasisVec b₂ s₂)) = 1 / 2 := by
  have hgen {i j : Fin 4} (hij : i ≠ j) :
      ∀ a b : Fin 2, Quaternion.normSq (quatInner
        (mubVec (if a = 0 then 1 else -1) (mubUnit i))
        (mubVec (if b = 0 then 1 else -1) (mubUnit j))) = 1 / 2
    | ⟨0, _⟩, ⟨0, _⟩ => normSq_mubVec_mubVec (by norm_num) (by norm_num) hij
    | ⟨0, _⟩, ⟨1, _⟩ => normSq_mubVec_mubVec (by norm_num) (by norm_num) hij
    | ⟨1, _⟩, ⟨0, _⟩ => normSq_mubVec_mubVec (by norm_num) (by norm_num) hij
    | ⟨1, _⟩, ⟨1, _⟩ => normSq_mubVec_mubVec (by norm_num) (by norm_num) hij
  have hstd (i : Fin 4) (s₀ : Fin 2) :
      ∀ s : Fin 2, Quaternion.normSq (quatInner (mubBasisVec 0 s₀)
        (mubVec (if s = 0 then 1 else -1) (mubUnit i))) = 1 / 2
    | ⟨0, _⟩ => normSq_std_mubVec s₀ (by norm_num) i
    | ⟨1, _⟩ => normSq_std_mubVec s₀ (by norm_num) i
  have hstd' (i : Fin 4) (s₀ : Fin 2) :
      ∀ s : Fin 2, Quaternion.normSq (quatInner
        (mubVec (if s = 0 then 1 else -1) (mubUnit i)) (mubBasisVec 0 s₀)) = 1 / 2
    | ⟨0, _⟩ => normSq_mubVec_std s₀ (by norm_num) i
    | ⟨1, _⟩ => normSq_mubVec_std s₀ (by norm_num) i
  have hmub (k : ℕ) (hk : k + 1 < 5) (s : Fin 2) :
      mubBasisVec ⟨k + 1, hk⟩ s = mubVec (if s = 0 then 1 else -1) (mubUnit ⟨k, by omega⟩) := by
    match k, s with
    | 0, ⟨0, _⟩ => rfl
    | 0, ⟨1, _⟩ => rfl
    | 1, ⟨0, _⟩ => rfl
    | 1, ⟨1, _⟩ => rfl
    | 2, ⟨0, _⟩ => rfl
    | 2, ⟨1, _⟩ => rfl
    | 3, ⟨0, _⟩ => rfl
    | 3, ⟨1, _⟩ => rfl
  match b₁, b₂ with
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hb
  | ⟨0, _⟩, ⟨k + 1, hk⟩ => rw [hmub k hk]; exact hstd ⟨k, by omega⟩ s₁ s₂
  | ⟨k + 1, hk⟩, ⟨0, _⟩ => rw [hmub k hk]; exact hstd' ⟨k, by omega⟩ s₂ s₁
  | ⟨k₁ + 1, hk₁⟩, ⟨k₂ + 1, hk₂⟩ =>
    rw [hmub k₁ hk₁, hmub k₂ hk₂]
    exact hgen (fun h ↦ hb (by ext; simpa using congrArg Fin.val h)) s₁ s₂

private lemma mub_span_eq_orthSystem (q : ℍ[ℝ]) (hq : Quaternion.normSq q = 1) :
    ({ℍ[ℝ]ᵐᵒᵖ ∙ mubVec 1 q, ℍ[ℝ]ᵐᵒᵖ ∙ mubVec (-1) q} :
      Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) = orthSystem q := by
  have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) ≠ 0 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp only [Quaternion.re_coe, Quaternion.re_zero, inv_eq_zero] at hre
    exact (Real.sqrt_pos.mpr (by norm_num)).ne' hre
  have hu : IsUnit (MulOpposite.op (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ])) :=
    IsUnit.mk0 _ fun h ↦ hne (congrArg MulOpposite.unop h)
  have hv0 : mubVec 1 q =
      MulOpposite.op (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) • (![1, q] : Fin 2 → ℍ[ℝ]) := by
    refine vec2_ext (by simp only [mubVec, Pi.smul_apply, Matrix.cons_val_zero, op_smul_eq_mul,
      one_mul]) ?_
    simp only [mubVec, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, op_smul_eq_mul,
      one_mul, coe_mul_comm_quat]
  have hv1 : mubVec (-1) q =
      MulOpposite.op (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) • (![1, -q] : Fin 2 → ℍ[ℝ]) := by
    refine vec2_ext (by simp only [mubVec, Pi.smul_apply, Matrix.cons_val_zero, op_smul_eq_mul,
      one_mul]) ?_
    simp only [mubVec, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, op_smul_eq_mul,
      neg_mul, one_mul, Quaternion.coe_neg, coe_mul_comm_quat]
  have hspan0 : (ℍ[ℝ]ᵐᵒᵖ ∙ mubVec 1 q) = ℍ[ℝ]ᵐᵒᵖ ∙ (![1, q] : Fin 2 → ℍ[ℝ]) := by
    rw [hv0]; exact Submodule.span_singleton_smul_eq hu _
  have hspan1 : (ℍ[ℝ]ᵐᵒᵖ ∙ mubVec (-1) q) = ℍ[ℝ]ᵐᵒᵖ ∙ (![-(star q), 1] : Fin 2 → ℍ[ℝ]) := by
    have hq_ne : q ≠ 0 := fun h ↦ by rw [h, map_zero] at hq; norm_num at hq
    have hstar : star q * q = 1 := by rw [Quaternion.star_mul_self, hq, Quaternion.coe_one]
    have hvec : (![1, -q] : Fin 2 → ℍ[ℝ]) =
        MulOpposite.op (-q) • (![-(star q), 1] : Fin 2 → ℍ[ℝ]) := by
      refine vec2_ext ?_ ?_
      · simp [hstar]
      · simp
    rw [hv1, Submodule.span_singleton_smul_eq hu, hvec]
    exact Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ fun h ↦ neg_ne_zero.mpr hq_ne (congrArg MulOpposite.unop h)) _
  rw [orthSystem_def, hspan0, hspan1]

/-- **Example `KMUBexample`** (lines 2338–2364): The 5 orthonormal bases `mubBasisVec b`
($b \in \mathrm{Fin}\,5$) are pairwise mutually unbiased and span the exact 5 systems of
imprimitivity of $K = G(2, 1, 1, 2)$, while $G(4, 1, 2, 2)$ has exactly $3$ systems. -/
theorem example_KMUBexample :
    (∀ b s, quatInner (mubBasisVec b s) (mubBasisVec b s) = 1) ∧
    (∀ b, quatInner (mubBasisVec b 0) (mubBasisVec b 1) = 0) ∧
    (∀ b₁ b₂, b₁ ≠ b₂ → ∀ s₁ s₂,
      Quaternion.normSq (quatInner (mubBasisVec b₁ s₁) (mubBasisVec b₂ s₂)) = 1 / 2) ∧
    (∀ b : Fin 5, IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2)
      {ℍ[ℝ]ᵐᵒᵖ ∙ mubBasisVec b 0, ℍ[ℝ]ᵐᵒᵖ ∙ mubBasisVec b 1}) ∧
    Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2) S} = 5 ∧
    Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 4 1 2 2) S} = 3 := by
  have hsys : ∀ b : Fin 5, IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2)
      {ℍ[ℝ]ᵐᵒᵖ ∙ mubBasisVec b 0, ℍ[ℝ]ᵐᵒᵖ ∙ mubBasisVec b 1} :=
    fin5_cases
      (by
        have h0 : ({ℍ[ℝ]ᵐᵒᵖ ∙ mubBasisVec 0 0, ℍ[ℝ]ᵐᵒᵖ ∙ mubBasisVec 0 1} :
            Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) = orthSystem (0 : ℍ[ℝ]) := by
          rw [orthSystem_zero]; rfl
        rw [h0]; exact (quatDicyclicGroup_2112_systems _).mpr (Or.inl rfl))
      (by
        change IsImprimitivitySystem _ {ℍ[ℝ]ᵐᵒᵖ ∙ mubVec 1 (mubUnit 0),
          ℍ[ℝ]ᵐᵒᵖ ∙ mubVec (-1) (mubUnit 0)}
        rw [mub_span_eq_orthSystem _ (mubUnit_normSq 0)]
        exact (quatDicyclicGroup_2112_systems _).mpr (Or.inr (Or.inl rfl)))
      (by
        change IsImprimitivitySystem _ {ℍ[ℝ]ᵐᵒᵖ ∙ mubVec 1 (mubUnit 1),
          ℍ[ℝ]ᵐᵒᵖ ∙ mubVec (-1) (mubUnit 1)}
        rw [mub_span_eq_orthSystem _ (mubUnit_normSq 1)]
        exact (quatDicyclicGroup_2112_systems _).mpr (Or.inr (Or.inr (Or.inl rfl))))
      (by
        change IsImprimitivitySystem _ {ℍ[ℝ]ᵐᵒᵖ ∙ mubVec 1 (mubUnit 2),
          ℍ[ℝ]ᵐᵒᵖ ∙ mubVec (-1) (mubUnit 2)}
        rw [mub_span_eq_orthSystem _ (mubUnit_normSq 2)]
        exact (quatDicyclicGroup_2112_systems _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (by
        change IsImprimitivitySystem _ {ℍ[ℝ]ᵐᵒᵖ ∙ mubVec 1 (mubUnit 3),
          ℍ[ℝ]ᵐᵒᵖ ∙ mubVec (-1) (mubUnit 3)}
        rw [mub_span_eq_orthSystem _ (mubUnit_normSq 3)]
        exact (quatDicyclicGroup_2112_systems _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  exact ⟨mubBasisVec_norm_one, mubBasisVec_orth, fun _ _ hb ↦ mubBasisVec_mutually_unbiased hb,
    hsys, natCard_quatDicyclicGroup_2112_systems, natCard_quatDicyclicGroup_4122_systems⟩

end ExamplesRealComplexMUB

/-! ### 3. Final Example: Injectivity Analysis of $G(n,a,b,r) \mapsto G(2n/a, 2n/(ar), 2)$ -/

section FinalExampleMap

/-- **Final Example (line 2435, fixed-$n$ injectivity)**: For any fixed $n \ge 1$, the map
$(a, b, r) \in \Lambda_n \mapsto (2n/a, 2n/(ar))$ sending $G(n,a,b,r)$ to its complex subgroup
$G(2n/a, 2n/(ar), 2)$ is injective. -/
theorem dicyclic_to_complex_map_inj_fixed_n {n a₁ b₁ r₁ a₂ b₂ r₂ : ℕ} (hn : 1 ≤ n)
    (h1 : (a₁, b₁, r₁) ∈ lambdaIndexSet n) (h2 : (a₂, b₂, r₂) ∈ lambdaIndexSet n)
    (hm : 2 * n / a₁ = 2 * n / a₂) (hp : 2 * n / (a₁ * r₁) = 2 * n / (a₂ * r₂)) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  obtain ⟨hab₁, hr₁⟩ := mem_lambdaIndexSet_iff.mp h1
  obtain ⟨hab₂, hr₂⟩ := mem_lambdaIndexSet_iff.mp h2
  obtain ⟨ha₁_pos, _, _, ha₁_dvd, hb₁_dvd, hcop₁⟩ := mem_omegaIndexSet_iff.mp hab₁
  obtain ⟨ha₂_pos, _, _, ha₂_dvd, hb₂_dvd, hcop₂⟩ := mem_omegaIndexSet_iff.mp hab₂
  have hab₁_dvd : a₁ * b₁ ∣ n := hcop₁.mul_dvd_of_dvd_of_dvd ha₁_dvd hb₁_dvd
  have hab₂_dvd : a₂ * b₂ ∣ n := hcop₂.mul_dvd_of_dvd_of_dvd ha₂_dvd hb₂_dvd
  have ha₁_eq : a₁ = a₂ := by
    have hmul1 : a₁ * (2 * n / a₁) = 2 * n := Nat.mul_div_cancel' (dvd_mul_of_dvd_right ha₁_dvd 2)
    have hmul2 : a₂ * (2 * n / a₂) = 2 * n := Nat.mul_div_cancel' (dvd_mul_of_dvd_right ha₂_dvd 2)
    have hq_pos : 0 < 2 * n / a₂ := Nat.div_pos (by
      have := Nat.le_of_dvd (by omega) ha₂_dvd; omega) (by omega)
    rw [hm] at hmul1
    exact Nat.eq_of_mul_eq_mul_right hq_pos (hmul1.trans hmul2.symm)
  subst ha₁_eq
  have har₁_dvd : a₁ * r₁ ∣ 2 * n := by
    rcases hr₁ with rfl | ⟨_, rfl⟩
    · refine ⟨2 * b₁, ?_⟩
      have hmul : a₁ * b₁ * (n / (a₁ * b₁)) = n := Nat.mul_div_cancel' hab₁_dvd
      linarith
    · refine ⟨b₁, ?_⟩
      have hmul : a₁ * b₁ * (2 * n / (a₁ * b₁)) = 2 * n :=
        Nat.mul_div_cancel' (dvd_mul_of_dvd_right hab₁_dvd 2)
      linarith
  have har₂_dvd : a₁ * r₂ ∣ 2 * n := by
    rcases hr₂ with rfl | ⟨_, rfl⟩
    · refine ⟨2 * b₂, ?_⟩
      have hmul : a₁ * b₂ * (n / (a₁ * b₂)) = n := Nat.mul_div_cancel' hab₂_dvd
      linarith
    · refine ⟨b₂, ?_⟩
      have hmul : a₁ * b₂ * (2 * n / (a₁ * b₂)) = 2 * n :=
        Nat.mul_div_cancel' (dvd_mul_of_dvd_right hab₂_dvd 2)
      linarith
  have har_eq : a₁ * r₁ = a₁ * r₂ := by
    have hmul1 : a₁ * r₁ * (2 * n / (a₁ * r₁)) = 2 * n := Nat.mul_div_cancel' har₁_dvd
    have hmul2 : a₁ * r₂ * (2 * n / (a₁ * r₂)) = 2 * n := Nat.mul_div_cancel' har₂_dvd
    have hr₂_pos : 0 < r₂ := by
      rcases hr₂ with rfl | ⟨_, rfl⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hab₂_dvd) (by
          have := Nat.pos_of_dvd_of_pos hb₂_dvd (by omega); positivity)
      · exact Nat.div_pos (by have := Nat.le_of_dvd (by omega) hab₂_dvd; omega) (by
          have := Nat.pos_of_dvd_of_pos hb₂_dvd (by omega); positivity)
    have hq_pos : 0 < 2 * n / (a₁ * r₂) :=
      Nat.div_pos (Nat.le_of_dvd (by omega) har₂_dvd) (by positivity)
    rw [hp] at hmul1
    exact Nat.eq_of_mul_eq_mul_right hq_pos (hmul1.trans hmul2.symm)
  have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_left (by omega) har_eq
  subst hr_eq
  have hb_eq : b₁ = b₂ := by
    rcases hr₁ with h1r | ⟨hodd₁, h1r⟩ <;> rcases hr₂ with h2r | ⟨hodd₂, h2r⟩
    · have h1m : a₁ * b₁ * r₁ = n := by rw [h1r]; exact Nat.mul_div_cancel' hab₁_dvd
      have h2m : a₁ * b₂ * r₁ = n := by rw [h2r]; exact Nat.mul_div_cancel' hab₂_dvd
      have hr1_pos : 0 < r₁ := by
        rw [h1r]; exact Nat.div_pos (Nat.le_of_dvd (by omega) hab₁_dvd)
          (by have := Nat.pos_of_dvd_of_pos hb₁_dvd (by omega); positivity)
      have : a₁ * b₁ = a₁ * b₂ := Nat.eq_of_mul_eq_mul_right hr1_pos (h1m.trans h2m.symm)
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · exfalso
      have h1m : a₁ * b₁ * r₁ = n := by rw [h1r]; exact Nat.mul_div_cancel' hab₁_dvd
      have h2m : a₁ * b₂ * r₁ = 2 * n := by
        rw [h2r]; exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hab₂_dvd 2)
      have hr1_pos : 0 < r₁ := by
        rw [h1r]; exact Nat.div_pos (Nat.le_of_dvd (by omega) hab₁_dvd)
          (by have := Nat.pos_of_dvd_of_pos hb₁_dvd (by omega); positivity)
      have h2b : a₁ * b₂ = 2 * (a₁ * b₁) :=
        Nat.eq_of_mul_eq_mul_right hr1_pos (by linarith)
      rcases hodd₂ with ⟨k, hk⟩; omega
    · exfalso
      have h1m : a₁ * b₁ * r₁ = 2 * n := by
        rw [h1r]; exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hab₁_dvd 2)
      have h2m : a₁ * b₂ * r₁ = n := by rw [h2r]; exact Nat.mul_div_cancel' hab₂_dvd
      have hr1_pos : 0 < r₁ := by
        rw [h2r]; exact Nat.div_pos (Nat.le_of_dvd (by omega) hab₂_dvd)
          (by have := Nat.pos_of_dvd_of_pos hb₂_dvd (by omega); positivity)
      have h2b : a₁ * b₁ = 2 * (a₁ * b₂) :=
        Nat.eq_of_mul_eq_mul_right hr1_pos (by linarith)
      rcases hodd₁ with ⟨k, hk⟩; omega
    · have h1m : a₁ * b₁ * r₁ = 2 * n := by
        rw [h1r]; exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hab₁_dvd 2)
      have h2m : a₁ * b₂ * r₁ = 2 * n := by
        rw [h2r]; exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hab₂_dvd 2)
      have hr1_pos : 0 < r₁ := by
        rw [h1r]; exact Nat.div_pos (by have := Nat.le_of_dvd (by omega) hab₁_dvd; omega)
          (by have := Nat.pos_of_dvd_of_pos hb₁_dvd (by omega); positivity)
      have : a₁ * b₁ = a₁ * b₂ := Nat.eq_of_mul_eq_mul_right hr1_pos (h1m.trans h2m.symm)
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
  exact ⟨rfl, hb_eq, rfl⟩

/-- **Final Example (line 2435, varying-$n$ non-injectivity)**: Across varying $n$, the distinct
quaternionic reflection groups $G(6, 1, 3, 2)$ ($3$ systems) and $G(12, 2, 3, 2)$ ($1$ system)
both map to the same complex subgroup $G(12, 6, 2)$. -/
theorem dicyclic_to_complex_map_not_inj_varying_n :
    (1, 3, 2) ∈ lambdaIndexSet 6 ∧
    (2, 3, 2) ∈ lambdaIndexSet 12 ∧
    complexImprimitiveGroup (2 * 6 / 1) (2 * 6 / (1 * 2)) =
      complexImprimitiveGroup (2 * 12 / 2) (2 * 12 / (2 * 2)) ∧
    quatDicyclicGroup 6 1 3 2 ≠ quatDicyclicGroup 12 2 3 2 := by
  have h6 : (1, 3, 2) ∈ lambdaIndexSet 6 := by decide
  have h12 : (2, 3, 2) ∈ lambdaIndexSet 12 := by decide
  refine ⟨h6, h12, rfl, fun hgrp ↦ ?_⟩
  have h3 : Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 6 1 3 2) S} = 3 :=
    natCard_systems_quatDicyclicGroup_n1nhalf2 (n := 6) (by norm_num) ⟨3, rfl⟩
  have h1 : Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 12 2 3 2) S} = 1 := by
    have heq : {S | IsImprimitivitySystem (quatDicyclicGroup 12 2 3 2) S} =
        {S | S = orthSystem (0 : ℍ[ℝ])} := by
      ext S; exact quatDicyclicGroup_12_2_3_2_systems_iff S
    rw [heq]; exact natCard_singleton_set _
  rw [hgrp, h1] at h3; norm_num at h3

end FinalExampleMap

end Papers.arxiv_2601_17075
end
