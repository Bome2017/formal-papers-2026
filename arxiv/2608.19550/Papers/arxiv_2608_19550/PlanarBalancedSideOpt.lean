module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.PlanarOptimalityBase

import Mathlib.FieldTheory.Finite.Basic

/-!
# Balanced vs. Unbalanced Side Configurations in $\mathrm{PG}(2, q)$

This module proves that among all planar weak arcs supported on the sides of the fundamental
triangle containing the fundamental points $P_0, P_1, P_2$ with fixed total edge-interior count
$a_1 + a_2 + a_3 = 3a$, balanced quasi-arcs of parameter $a$ strictly minimize the worst-case
recovery expectation $M(\mathscr{G}^{a_1, a_2, a_3})$, together with an explicit non-vacuity
witness in $\mathrm{PG}(2, \mathbb{F}_5)$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_balanced_le_unbalanced`: weak
  minimization $M(S_{\mathrm{bal}}) \le M(S)$ for $a_1 + a_2 + a_3 = 3a$.
* `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_balanced_eq_unbalanced_iff`: equality
  $M(S_{\mathrm{bal}}) = M(S)$ holds iff $a_1 = a_2 = a_3 = a$.
* `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_balanced_lt_unbalanced_iff`: strict
  inequality $M(S_{\mathrm{bal}}) < M(S)$ iff $(a_1, a_2, a_3) \ne (a, a, a)$.
* `Papers.arxiv_2608_19550.exists_balanced_vs_unbalanced_witness_zmod_five`: explicit witness
  in $\mathrm{PG}(2, \mathbb{F}_5)$ ($a = 1$, $(a_1, a_2, a_3) = (1, 2, 0)$).

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`), Section 3.2, Proposition  (lines 1083–1140).
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### Balanced vs. Unbalanced Side Configurations (`prop:balbetter`) -/

section BalancedSideOptimality

private lemma avg_multisetRecoveryExpectation_weakArc_sides {F : Type*} [Field F] [Fintype F]
    {S : Set (PG 2 F)} {a a₁ a₂ a₃ : ℕ}
    (hwa : IsWeakArc (fundamentalPoint 2 F) S)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁)
    (ha₂ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 2) = a₂)
    (ha₃ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 1) = a₃)
    (hsum : a₁ + a₂ + a₃ = 3 * a) :
    multisetRecoveryExpectation (fundamentalPoint 2 F 0) (setMultiset S) +
      multisetRecoveryExpectation (fundamentalPoint 2 F 1) (setMultiset S) +
      multisetRecoveryExpectation (fundamentalPoint 2 F 2) (setMultiset S) =
    9 + (sidePhi (3 * a + 3) a₁ + sidePhi (3 * a + 3) a₂ + sidePhi (3 * a + 3) a₃) := by
  have hn : 3 + a₁ + a₂ + a₃ = 3 * a + 3 := by omega
  have he0 := multisetRecoveryExpectation_fundamentalPoint_zero_of_weakArc_sides
    hwa hP hS ha₁ ha₂ ha₃
  dsimp only at he0; rw [hn] at he0
  have he_perm : ∀ i : Fin 3,
      let σ : Equiv.Perm (Fin 3) := Equiv.swap i 0
      let f := Projectivization.mapEquiv (permLinearEquiv F σ)
      multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset S) =
        3 - (((Set.ncard ((f '' S) ∩ edgeInterior (fundamentalPoint 2 F) 0 2) + 1).choose 2 : ℝ) +
          ((Set.ncard ((f '' S) ∩ edgeInterior (fundamentalPoint 2 F) 0 1) + 1).choose 2 : ℝ)) /
            ((3 * a + 3 - 1).choose 2 : ℝ) +
          binomialRatioSum (3 * a + 3)
            (Set.ncard ((f '' S) ∩ edgeInterior (fundamentalPoint 2 F) 1 2) + 2) := by
    intro i σ f
    rw [multisetRecoveryExpectation_perm σ i S, Equiv.swap_apply_left]
    have hwa' := (isWeakArc_image_permLinearEquiv_iff σ).mpr hwa
    have hP' : ∀ m, fundamentalPoint 2 F m ∈ f '' S := fun m ↦
      ⟨fundamentalPoint 2 F (σ.symm m), hP _, by
        simpa [f] using mapEquiv_permLinearEquiv_fundamentalPoint (F := F) σ (σ.symm m)⟩
    have hS' : f '' S ⊆ simplexEdges (fundamentalPoint 2 F) := by
      conv_rhs => rw [← image_permLinearEquiv_simplexEdges (F := F) σ]
      exact Set.image_subset_iff.mpr fun x hx ↦ ⟨x, hS hx, rfl⟩
    have hsum' : 3 + Set.ncard ((f '' S) ∩ edgeInterior (fundamentalPoint 2 F) 1 2) +
        Set.ncard ((f '' S) ∩ edgeInterior (fundamentalPoint 2 F) 0 2) +
        Set.ncard ((f '' S) ∩ edgeInterior (fundamentalPoint 2 F) 0 1) = 3 * a + 3 := by
      have hc := ncard_triangle_sides_of_edgeInterior_counts hP' hS' rfl rfl rfl
      rw [Set.ncard_image_of_injective _ f.injective,
        ncard_triangle_sides_of_edgeInterior_counts hP hS ha₁ ha₂ ha₃] at hc; omega
    have h0 :=
      multisetRecoveryExpectation_fundamentalPoint_zero_of_weakArc_sides hwa' hP' hS' rfl rfl rfl
    dsimp only at h0; rw [hsum'] at h0; exact h0
  have hcount_perm : ∀ (σ : Equiv.Perm (Fin 3)) (u v : Fin 3),
      Set.ncard ((Projectivization.mapEquiv (permLinearEquiv F σ) '' S) ∩
        edgeInterior (fundamentalPoint 2 F) (σ u) (σ v)) =
      Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) u v) := by
    intro σ u v
    let f := Projectivization.mapEquiv (permLinearEquiv F σ)
    rw [← image_permLinearEquiv_edgeInterior, ← Set.image_inter f.injective,
      Set.ncard_image_of_injective _ f.injective]
  have he1 : multisetRecoveryExpectation (fundamentalPoint 2 F 1) (setMultiset S) =
      3 - (((a₁ + 1).choose 2 : ℝ) + ((a₃ + 1).choose 2 : ℝ)) / ((3 * a + 3 - 1).choose 2 : ℝ) +
        binomialRatioSum (3 * a + 3) (a₂ + 2) := by
    have hp := he_perm 1; dsimp only at hp
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 0
    have c12 := hcount_perm σ 0 2; have c02 := hcount_perm σ 1 2; have c01 := hcount_perm σ 1 0
    rw [show σ 0 = 1 from rfl, show σ 2 = 2 from rfl] at c12
    rw [show σ 1 = 0 from rfl, show σ 2 = 2 from rfl] at c02
    rw [show σ 1 = 0 from rfl, show σ 0 = 1 from rfl,
      edgeInterior_comm (fundamentalPoint 2 F) 1 0] at c01
    rw [c12, c02, c01, ha₁, ha₂, ha₃] at hp; exact hp
  have he2 : multisetRecoveryExpectation (fundamentalPoint 2 F 2) (setMultiset S) =
      3 - (((a₂ + 1).choose 2 : ℝ) + ((a₁ + 1).choose 2 : ℝ)) / ((3 * a + 3 - 1).choose 2 : ℝ) +
        binomialRatioSum (3 * a + 3) (a₃ + 2) := by
    have hp := he_perm 2; dsimp only at hp
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 2 0
    have c12 := hcount_perm σ 1 0; have c02 := hcount_perm σ 2 0; have c01 := hcount_perm σ 2 1
    rw [show σ 1 = 1 from rfl, show σ 0 = 2 from rfl,
      edgeInterior_comm (fundamentalPoint 2 F) 1 0] at c12
    rw [show σ 2 = 0 from rfl, show σ 0 = 2 from rfl,
      edgeInterior_comm (fundamentalPoint 2 F) 2 0] at c02
    rw [show σ 2 = 0 from rfl, show σ 1 = 1 from rfl,
      edgeInterior_comm (fundamentalPoint 2 F) 2 1] at c01
    rw [c12, c02, c01, ha₁, ha₂, ha₃] at hp; exact hp
  rw [he0, he1, he2, sidePhi_def, sidePhi_def, sidePhi_def]; ring

/-- **Proposition  (weak inequality)**: Among all planar weak arcs
supported on the sides of the fundamental triangle containing $P_0, P_1, P_2$ with total size
$3 + 3a$, a balanced quasi-arc of parameter $a$ minimizes the worst-case recovery expectation:
$M(\mathscr{G}^{a, a, a}) \le M(\mathscr{G}^{a_1, a_2, a_3})$. -/
theorem worstCaseRecoveryExpectation_balanced_le_unbalanced {F : Type*} [Field F] [Fintype F]
    {S_bal S : Set (PG 2 F)} {a a₁ a₂ a₃ : ℕ}
    (hbal : IsBalancedQuasiArc (fundamentalPoint 2 F) a S_bal)
    (hwa : IsWeakArc (fundamentalPoint 2 F) S)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁)
    (ha₂ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 2) = a₂)
    (ha₃ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 1) = a₃)
    (hsum : a₁ + a₂ + a₃ = 3 * a) :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S_bal) ≤
      worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S) := by
  rw [worstCaseRecoveryExpectation_of_isBalancedQuasiArc hbal]
  have havg := avg_multisetRecoveryExpectation_weakArc_sides hwa hP hS ha₁ ha₂ ha₃ hsum
  have hphi := three_mul_sidePhi_le hsum
  have hm0 := multisetRecoveryExpectation_le_worstCase (fundamentalPoint 2 F) (setMultiset S) 0
  have hm1 := multisetRecoveryExpectation_le_worstCase (fundamentalPoint 2 F) (setMultiset S) 1
  have hm2 := multisetRecoveryExpectation_le_worstCase (fundamentalPoint 2 F) (setMultiset S) 2
  linarith

/-- **Proposition  (equality characterization)**: For any planar balanced
quasi-arc $S_{\mathrm{bal}}$ of parameter $a$ and any planar weak arc $S$ supported on the
fundamental triangle sides with $a_1 + a_2 + a_3 = 3a$, equality
$M(S_{\mathrm{bal}}) = M(S)$ holds if and only if $a_1 = a_2 = a_3 = a$. -/
theorem worstCaseRecoveryExpectation_balanced_eq_unbalanced_iff {F : Type*} [Field F] [Fintype F]
    {S_bal S : Set (PG 2 F)} {a a₁ a₂ a₃ : ℕ}
    (hbal : IsBalancedQuasiArc (fundamentalPoint 2 F) a S_bal)
    (hwa : IsWeakArc (fundamentalPoint 2 F) S)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁)
    (ha₂ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 2) = a₂)
    (ha₃ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 1) = a₃)
    (hsum : a₁ + a₂ + a₃ = 3 * a) :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S_bal) =
        worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S) ↔
      a₁ = a ∧ a₂ = a ∧ a₃ = a := by
  constructor
  · intro heq; by_contra hne
    have hphi_lt := (three_mul_sidePhi_lt_iff hsum).mpr hne
    have havg := avg_multisetRecoveryExpectation_weakArc_sides hwa hP hS ha₁ ha₂ ha₃ hsum
    have hm0 := multisetRecoveryExpectation_le_worstCase (fundamentalPoint 2 F) (setMultiset S) 0
    have hm1 := multisetRecoveryExpectation_le_worstCase (fundamentalPoint 2 F) (setMultiset S) 1
    have hm2 := multisetRecoveryExpectation_le_worstCase (fundamentalPoint 2 F) (setMultiset S) 2
    rw [worstCaseRecoveryExpectation_of_isBalancedQuasiArc hbal] at heq; linarith
  · rintro ⟨h1, h2, h3⟩
    have hS_bal : IsBalancedQuasiArc (fundamentalPoint 2 F) a S := by
      rw [isBalancedQuasiArc_iff]
      have _ : Finite (Fin 3 → F) := Pi.finite
      refine ⟨hwa, hP, hS, fun i j hij ↦ ⟨Set.toFinite _, ?_⟩⟩
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij | exact ha₃.trans h3 | exact ha₂.trans h2 | exact ha₁.trans h1
        | (rw [edgeInterior_comm]; exact ha₃.trans h3)
        | (rw [edgeInterior_comm]; exact ha₂.trans h2)
        | (rw [edgeInterior_comm]; exact ha₁.trans h1)
    rw [worstCaseRecoveryExpectation_of_isBalancedQuasiArc hbal,
      worstCaseRecoveryExpectation_of_isBalancedQuasiArc hS_bal]

/-- **Proposition  (strict inequality)**: For any planar balanced
quasi-arc $S_{\mathrm{bal}}$ of parameter $a$ and any planar weak arc $S$ supported on the
fundamental triangle sides with $a_1 + a_2 + a_3 = 3a$, strict inequality
$M(S_{\mathrm{bal}}) < M(S)$ holds if and only if $(a_1, a_2, a_3) \ne (a, a, a)$. -/
theorem worstCaseRecoveryExpectation_balanced_lt_unbalanced_iff {F : Type*} [Field F] [Fintype F]
    {S_bal S : Set (PG 2 F)} {a a₁ a₂ a₃ : ℕ}
    (hbal : IsBalancedQuasiArc (fundamentalPoint 2 F) a S_bal)
    (hwa : IsWeakArc (fundamentalPoint 2 F) S)
    (hP : ∀ i, fundamentalPoint 2 F i ∈ S)
    (hS : S ⊆ simplexEdges (fundamentalPoint 2 F))
    (ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 1 2) = a₁)
    (ha₂ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 2) = a₂)
    (ha₃ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 F) 0 1) = a₃)
    (hsum : a₁ + a₂ + a₃ = 3 * a) :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S_bal) <
        worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset S) ↔
      ¬ (a₁ = a ∧ a₂ = a ∧ a₃ = a) := by
  rw [lt_iff_le_and_ne, ne_eq,
    worstCaseRecoveryExpectation_balanced_eq_unbalanced_iff
      hbal hwa hP hS ha₁ ha₂ ha₃ hsum]
  exact and_iff_right_of_imp fun _ ↦
    worstCaseRecoveryExpectation_balanced_le_unbalanced hbal hwa hP hS ha₁ ha₂ ha₃ hsum

/-- Local primality witness `Fact (Nat.Prime 5)` providing `Field (ZMod 5)` for the explicit
$\mathbb{F}_5$ witness of Proposition . -/
local instance instFactPrimeFiveBalOpt : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-vacuity witness over $\mathbb{F}_5$ ($a = 1$, $(a_1, a_2, a_3) = (1, 2, 0)$)
realizing the strict inequality $M(S_{\mathrm{bal}}) < M(S)$ of Proposition
. -/
theorem exists_balanced_vs_unbalanced_witness_zmod_five :
    ∃ S_bal S : Set (PG 2 (ZMod 5)),
      IsBalancedQuasiArc (fundamentalPoint 2 (ZMod 5)) 1 S_bal ∧
      IsWeakArc (fundamentalPoint 2 (ZMod 5)) S ∧
      (∀ i, fundamentalPoint 2 (ZMod 5) i ∈ S) ∧
      S ⊆ simplexEdges (fundamentalPoint 2 (ZMod 5)) ∧
      Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 1 2) = 1 ∧
      Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 0 2) = 2 ∧
      Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 0 1) = 0 ∧
      worstCaseRecoveryExpectation (fundamentalPoint 2 (ZMod 5)) (setMultiset S_bal) <
        worstCaseRecoveryExpectation (fundamentalPoint 2 (ZMod 5)) (setMultiset S) := by
  let u₁ : (ZMod 5)ˣ := Units.mk0 1 (by decide)
  let u₂ : (ZMod 5)ˣ := Units.mk0 2 (by decide)
  let S_bal :=
    planarQuasiArcSet ({u₁} : Set (ZMod 5)ˣ) ({u₁} : Set (ZMod 5)ˣ) ({u₂} : Set (ZMod 5)ˣ)
  let S :=
    planarQuasiArcSet (∅ : Set (ZMod 5)ˣ) ({u₁} : Set (ZMod 5)ˣ) ({u₁, u₂} : Set (ZMod 5)ˣ)
  have hbal : IsBalancedQuasiArc (fundamentalPoint 2 (ZMod 5)) 1 S_bal := by
    rw [isBalancedQuasiArc_planarQuasiArcSet_iff]
    refine ⟨?_, Set.ncard_singleton _, Set.ncard_singleton _, Set.ncard_singleton _⟩
    rw [Set.disjoint_left]; rintro z ⟨a, ha, b, hb, rfl⟩ hc
    rw [Set.mem_singleton_iff] at ha hb hc; subst ha hb
    exact absurd (congr_arg Units.val hc) (by decide)
  have hwa : IsWeakArc (fundamentalPoint 2 (ZMod 5)) S := by
    rw [isWeakArc_planarQuasiArcSet_iff, Set.empty_mul]; exact disjoint_bot_left
  have ha₁ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 1 2) = 1 := by
    rw [planarQuasiArcSet_inter_edgeInterior_12,
      Set.ncard_image_of_injective _ injective_planarSidePoint23, Set.ncard_singleton]
  have ha₂ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 0 2) = 2 := by
    rw [planarQuasiArcSet_inter_edgeInterior_02,
      Set.ncard_image_of_injective _ injective_planarSidePoint13,
      Set.ncard_insert_of_notMem (fun h ↦
        absurd (congr_arg Units.val (Set.mem_singleton_iff.mp h)) (by decide)),
      Set.ncard_singleton]
  have ha₃ : Set.ncard (S ∩ edgeInterior (fundamentalPoint 2 (ZMod 5)) 0 1) = 0 := by
    rw [planarQuasiArcSet_inter_edgeInterior_01, Set.image_empty, Set.ncard_empty]
  refine ⟨S_bal, S, hbal, hwa, fundamentalPoint_mem_planarQuasiArcSet _ _ _,
    planarQuasiArcSet_subset_simplexEdges _ _ _, ha₁, ha₂, ha₃, ?_⟩
  exact (worstCaseRecoveryExpectation_balanced_lt_unbalanced_iff hbal hwa
    (fundamentalPoint_mem_planarQuasiArcSet _ _ _)
    (planarQuasiArcSet_subset_simplexEdges _ _ _) ha₁ ha₂ ha₃ (by omega)).mpr (by omega)

end BalancedSideOptimality

end Papers.arxiv_2608_19550
