module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.PolymerExpansion
import Mathlib.Data.Fin.VecNotation

/-!
# Source Discrepancy Disproofs and Non-Vacuity Witnesses

This module provides:
1. Standard-Lean-axioms disproofs of two typographical discrepancies in `arXiv:2606.29404v1`:
   * Line 405 (`\label{thm:dobrushin-sokal-polymer}`): the expanded connected-graph indicator
     written as $-\mathbf 1_{\{\bigcap_{j \in e} P_j = \varnothing\}}$ instead of
     $-\mathbf 1_{\{\bigcap_{j \in e} P_j \ne \varnothing\}}$.
   * Line 147 (definition display of $\kappa(\mathbf x)$): the missing minus sign in
     $e^{+\sum_{S \subset J : S \ne \varnothing} V(\mathbf x_S)}$ versus
     $\prod_{S \subset J : S \ne \varnothing} (1 + f(\mathbf x_S))$.
2. Concrete non-vacuity witnesses showing that the standing and theorem hypotheses of
   Theorem 2.1, Corollary 2.2, Theorem 2.4, and Corollary 2.5 are jointly inhabited on genuine
   multi-body lattice-gas models:
   * A finite 3-body hard-core model on `Fin 3`.
   * A countably infinite 3-body lattice gas on `ℕ` with decaying activities and non-trivial
     3-body interaction on `Λ = Set.univ`.

## Main declarations

* `Papers.«arxiv-2606.29404».erratum_boltzmann_pos_sign_disproof`: concrete `Unit` counterexample
  refuting the positive-sign exponential display at line 147.
* `Papers.«arxiv-2606.29404».erratum_thm24_neg_commonSite_disproof`: concrete `Fin 2` counterexample
  refuting the literal `¬ HasCommonSite` indicator in display line 405 of Theorem 2.4 under all
  hypotheses of Theorem 2.4.
* `Papers.«arxiv-2606.29404».witness_fin3_threeBody`: genuine 3-body hard-core model on `Fin 3`
  jointly satisfying the hypotheses of Theorem 2.1, Corollary 2.2, and Theorem 2.4.
* `Papers.«arxiv-2606.29404».witness_nat_infiniteLattice_threeBody`: countably infinite 3-body
  lattice gas on `ℕ` jointly satisfying the hypotheses of Theorem 2.1, Corollary 2.2, Theorem 2.4,
  and Corollary 2.5 on `Λ = Set.univ`.

## Source correspondence

* `arXiv:2606.29404v1`, Section 2 (lines 147, 241--268, 396--444).

## Formalization notes

* Line 405 (`\label{thm:dobrushin-sokal-polymer}`): negated overlap indicator in the connected-graph
  display; disproved in `erratum_thm24_neg_commonSite_disproof` and repaired in
  `dobrushin_sokal_polymer_expanded`.
* Line 147: missing minus sign in $\kappa(\mathbf x) = e^{+\sum V(\mathbf x_S)}$; disproved in
  `erratum_boltzmann_pos_sign_disproof`.
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

private lemma expENNReal_mono_ee {a b : ℝ≥0∞} (h : a ≤ b) :
    expENNReal a ≤ expENNReal b := by
  cases b with
  | top => rw [expENNReal_top]; exact le_top
  | coe b' =>
    cases a with
    | top => exact absurd (le_antisymm le_top h) ENNReal.coe_ne_top
    | coe a' =>
      rw [expENNReal_coe, expENNReal_coe]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by exact_mod_cast h))

private lemma isWeightFinite_of_finite {X : Type*} [Finite X] {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) : IsWeightFinite w (Set.univ : Set X) := by
  have : Fintype X := Fintype.ofFinite X
  rw [isWeightFinite_iff]
  refine ⟨fun x _ ↦ hw x, ?_⟩
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma isSimplePotential_of_two_smul_eq_top {X : Type*} {V : Potential X}
    (hV2 : ∀ x : X, V (2 • diracConfig x) = ⊤) : IsSimplePotential V := by
  rw [isSimplePotential_iff]
  intro x
  have htuple : (2 : ℕ) • diracConfig x = tupleConfig (fun _ : Fin 2 ↦ x) := by
    rw [tupleConfig_def, Fin.sum_univ_two, two_smul]
  rw [htuple, boltzmannFactor_tupleConfig_eq_prod]
  refine Finset.prod_eq_zero (i := Finset.univ) (by simp) ?_
  rw [tupleSubConfig_univ, ← htuple, mayerFun_apply, hV2 x, expNeg_top]
  ring

/-! ### 1. Disproof of the Line-147 Boltzmann Factor Sign Typo -/

/-- Disproof of the positive-sign exponential typo in the line-147 display of
`arXiv:2606.29404v1`: for the simple one-site potential $V$ on `Unit` with
$V(\delta_{()}) = 1$ and $V(2 \delta_{()}) = +\infty$, the Boltzmann factor at the 1-tuple
`fun _ : Fin 1 ↦ ()` is $e^{-1} \ne e^{+1}$. -/
theorem erratum_boltzmann_pos_sign_disproof :
    ∃ (V : Potential Unit), IsSimplePotential V ∧
      V (diracConfig ()) = (1 : ℂ) ∧
      boltzmannFactor V (tupleConfig (fun _ : Fin 1 ↦ ())) ≠
        Complex.exp (∑ S ∈ (Finset.univ : Finset (Fin 1)).powerset.erase ∅,
          match V (tupleSubConfig (fun _ : Fin 1 ↦ ()) S) with
          | ⊤ => 0
          | (c : ℂ) => c) := by
  let V : Potential Unit := fun n ↦
    if n = diracConfig () then (1 : ℂ)
    else if n = 2 • diracConfig () then ⊤
    else 0
  have hV1 : V (diracConfig ()) = (1 : ℂ) := by simp [V]
  have hV2 : ∀ x : Unit, V (2 • diracConfig x) = ⊤ := fun x ↦ by
    cases x
    have hne : (2 : ℕ) • diracConfig () ≠ diracConfig () := fun h ↦ by
      have h0 := congrArg (fun f : Unit →₀ ℕ ↦ f ()) h
      simp at h0
    simp [V, hne]
  have hV_simp : IsSimplePotential V := isSimplePotential_of_two_smul_eq_top hV2
  refine ⟨V, hV_simp, hV1, ?_⟩
  have hpow_erase : (Finset.univ : Finset (Fin 1)).powerset.erase ∅ = {Finset.univ} := by
    ext S; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true,
      Finset.mem_singleton]
    refine ⟨fun hne ↦ Finset.eq_univ_iff_forall.mpr fun i ↦ ?_,
      fun h ↦ h ▸ Finset.univ_nonempty.ne_empty⟩
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
    rwa [Subsingleton.elim i j]
  have hpow_filt :
      (Finset.univ : Finset (Fin 1)).powerset.filter Finset.Nonempty = {Finset.univ} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨j, hj⟩ ↦ Finset.eq_univ_iff_forall.mpr fun i ↦ (Subsingleton.elim i j) ▸ hj,
      fun h ↦ h ▸ Finset.univ_nonempty⟩
  have htup1 : tupleConfig (fun _ : Fin 1 ↦ ()) = diracConfig () := by
    rw [tupleConfig_def, Fin.sum_univ_one]
  have hbf : boltzmannFactor V (tupleConfig (fun _ : Fin 1 ↦ ())) = Complex.exp (-1) := by
    rw [boltzmannFactor_tupleConfig_eq_prod, hpow_filt, Finset.prod_singleton, tupleSubConfig_univ,
      htup1, one_add_mayerFun, hV1, expNeg_coe]
  rw [hbf, hpow_erase, Finset.sum_singleton, tupleSubConfig_univ, htup1, hV1]
  change Complex.exp (-1) ≠ Complex.exp 1
  intro heq
  have hnorm := congrArg (fun c : ℂ ↦ ‖c‖) heq
  rw [Complex.norm_exp, Complex.norm_exp] at hnorm
  simp only [Complex.neg_re, Complex.one_re] at hnorm
  have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-! ### 2. Disproof of the Line-405 Negated Overlap Indicator Typo in Theorem 2.4 -/

private noncomputable def fin2HardCorePot : Potential (Fin 2) := fun n ↦
  if n = 2 • diracConfig 0 ∨ n = 2 • diracConfig 1 ∨ n = finsetConfig Finset.univ then ⊤ else 0

private lemma fin2HardCorePot_dirac (x : Fin 2) : fin2HardCorePot (diracConfig x) = 0 := by
  dsimp only [fin2HardCorePot]
  have h1 : diracConfig x ≠ 2 • diracConfig 0 := fun h ↦ by
    have := congrArg configCard h
    rw [configCard_diracConfig, two_smul, configCard_add, configCard_diracConfig] at this; lia
  have h2 : diracConfig x ≠ 2 • diracConfig 1 := fun h ↦ by
    have := congrArg configCard h
    rw [configCard_diracConfig, two_smul, configCard_add, configCard_diracConfig] at this; lia
  have h3 : diracConfig x ≠ finsetConfig (Finset.univ : Finset (Fin 2)) := fun h ↦ by
    have := congrArg configCard h
    rw [configCard_diracConfig, configCard_finsetConfig, Finset.card_univ, Fintype.card_fin] at this
    lia
  simp [h1, h2, h3]

private lemma fin2HardCorePot_univ :
    fin2HardCorePot (finsetConfig (Finset.univ : Finset (Fin 2))) = ⊤ := by
  simp [fin2HardCorePot]

private lemma isSimplePotential_fin2HardCorePot : IsSimplePotential fin2HardCorePot :=
  isSimplePotential_of_two_smul_eq_top fun x ↦ by fin_cases x <;> simp [fin2HardCorePot]

private lemma ursellFun_fin2_univ :
    ursellFun fin2HardCorePot (finsetConfig (Finset.univ : Finset (Fin 2))) = -1 := by
  have htup : finsetConfig (Finset.univ : Finset (Fin 2)) = tupleConfig (fun i : Fin 2 ↦ i) := by
    rw [finsetConfig_def, tupleConfig_def]
  rw [htup, ursellFun_tupleConfig_eq_clusterUrsellTuple, clusterUrsellTuple_def]
  let h0 : Finset (Finset (Fin 2)) := {Finset.univ}
  have hh0_mem : h0 ∈ clusterHypergraphs (Fin 2) := by
    rw [mem_clusterHypergraphs]
    refine ⟨by simp [h0], ⟨fun i j ↦ ?_⟩⟩
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [primalSimpleGraph_adj]
      exact ⟨hij, Finset.univ, by simp [h0], Finset.mem_univ i, Finset.mem_univ j⟩
  have hzero : ∀ h ∈ clusterHypergraphs (Fin 2), h ≠ h0 →
      ∏ e ∈ h, mayerFun fin2HardCorePot (tupleSubConfig (fun i : Fin 2 ↦ i) e) = 0 := by
    intro h hh hne
    have hsub := (mem_clusterHypergraphs.mp hh).1
    have hconn := (mem_clusterHypergraphs.mp hh).2
    have h_univ_in : Finset.univ ∈ h := by
      rcases hconn.preconnected (0 : Fin 2) 1 with ⟨p⟩
      cases p with
      | @cons _ v _ hadj _ =>
        rcases primalSimpleGraph_adj.mp hadj with ⟨_, e, heh, hu, hv⟩
        have he_univ : e = Finset.univ := by
          ext k; simp only [Finset.mem_univ, iff_true]
          fin_cases v <;> fin_cases k <;> simp_all
        exact he_univ ▸ heh
    have hex : ∃ e ∈ h, e ≠ Finset.univ := by
      by_contra hall; push Not at hall
      apply hne; ext e
      simp only [h0, Finset.mem_singleton]
      exact ⟨hall e, fun h' ↦ h' ▸ h_univ_in⟩
    rcases hex with ⟨e, heh, hene⟩
    rcases hsub e heh with ⟨a, ha⟩
    have he_sing : e = {a} := by
      ext b; simp only [Finset.mem_singleton]
      refine ⟨fun hb ↦ ?_, fun hba ↦ hba ▸ ha⟩
      by_contra hba; apply hene
      ext k; simp only [Finset.mem_univ, iff_true]
      fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all
    refine Finset.prod_eq_zero heh ?_
    rw [he_sing, tupleSubConfig_def, Finset.sum_singleton, mayerFun_apply,
      fin2HardCorePot_dirac a, expNeg_zero, sub_self]
  rw [Finset.sum_eq_single h0 (fun h hh hne ↦ hzero h hh hne) (fun h ↦ absurd hh0_mem h)]
  rw [Finset.prod_singleton, tupleSubConfig_univ, ← htup, mayerFun_apply,
    fin2HardCorePot_univ, expNeg_top]; ring

/-- Concrete counterexample refuting the literal negated overlap indicator
$-\mathbf 1_{\{\bigcap_{j \in e} P_j = \varnothing\}}$ written in display line 405 of Theorem 2.4
(`arXiv:2606.29404v1`): on `X = Fin 2` with the simple pairwise hard-core potential
$V(\{0, 1\}) = +\infty$, $V(\delta_x) = 0$, $z \equiv \frac{1}{4}$, $A = \alpha \equiv 1$,
$r \equiv \frac{1}{2}$, and $\Lambda = \mathrm{univ}$, all hypotheses of Theorem 2.4 hold, yet the
literal `¬ HasCommonSite` series equals $-1/25$ (its exponential is $e^{-1/25}$), while
$Z_\Lambda(z) / (1 + z)^\Lambda = 24 / 25 \ne e^{-1/25}$. -/
theorem erratum_thm24_neg_commonSite_disproof :
    ∃ (V : Potential (Fin 2)) (z : Fin 2 → ℂ) (r α A : Fin 2 → ℝ),
      IsSimplePotential V ∧
      (∀ x, V (diracConfig x) = 0) ∧
      (∀ x, z x ≠ -1) ∧
      IsDobrushinPair r α ∧
      (∀ x, 0 ≤ A x) ∧
      (∀ x, ‖z x / (1 + z x)‖ₑ *
        ((1 + ENNReal.ofReal (A x)) * gammaProd V A x - ENNReal.ofReal (A x)) ≤
          ENNReal.ofReal (A x)) ∧
      (∀ x, ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) ≤ ENNReal.ofReal (α x)) ∧
      IsWeightFinite (fun x ↦ ‖z x‖) (Set.univ : Set (Fin 2)) ∧
      IsWeightFinite r (Set.univ : Set (Fin 2)) ∧
      let w := inducedPolymerWeight V z
      volPartitionFun V z Set.univ / (∏' x : (Set.univ : Set (Fin 2)), (1 + z x.1)) ≠
        Complex.exp (∑' m : ℕ+, ((m : ℕ).factorial : ℂ)⁻¹ *
          ∑' Ps : Fin m → polymersIn (Set.univ : Set (Fin 2)),
            (∏ j : Fin m, w (Ps j).1) *
              ∑ g ∈ connectedGraphs (Fin m),
                ∏ e ∈ g, @ite _ (¬ HasCommonSite (fun j ↦ (Ps j).1) e)
                  (Classical.propDecidable _) (-1 : ℂ) 0) := by
  classical
  let V : Potential (Fin 2) := fin2HardCorePot
  let z : Fin 2 → ℂ := fun _ ↦ (1 / 4 : ℂ)
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let r : Fin 2 → ℝ := dobrushinR α
  let A : Fin 2 → ℝ := fun _ ↦ 1
  have hp : IsDobrushinPair r α := isDobrushinPair_dobrushinR (fun _ ↦ zero_le_one)
  have hgamma : ∀ x : Fin 2, gammaProd V A x = 2 := fun x ↦ by
    rw [gammaProd_eq_tprod_of_one_le V (fun _ ↦ le_rfl) x]
    let u0 : {S : Finset (Fin 2) // x ∈ S ∧ S ≠ {x}} :=
      ⟨Finset.univ, Finset.mem_univ x, fun h ↦ by
        have hc := congrArg Finset.card h; simp at hc⟩
    have huniq : ∀ S : {S : Finset (Fin 2) // x ∈ S ∧ S ≠ {x}}, S = u0 := by
      rintro ⟨S, hxS, hne⟩
      refine Subtype.ext ?_
      ext y; simp only [u0, Finset.mem_univ, iff_true]
      by_cases hyx : y = x
      · exact hyx ▸ hxS
      · by_contra hyS; apply hne
        ext k; simp only [Finset.mem_singleton]
        refine ⟨fun hkS ↦ ?_, fun hkx ↦ hkx ▸ hxS⟩
        fin_cases x <;> fin_cases y <;> fin_cases k <;> simp_all
    rw [tprod_fintype, Finset.prod_eq_single u0 (fun b _ hb ↦ absurd (huniq b) hb)
      (fun h ↦ absurd (Finset.mem_univ u0) h)]
    dsimp only [u0, V, A]
    rw [mayerFun_apply, fin2HardCorePot_univ, expNeg_top, zero_sub, eNorm_neg, eNorm_one,
      ENNReal.ofReal_one, finsetPow_def, Finset.prod_const_one, mul_one]
    norm_num
  have hcond1 : ∀ x : Fin 2, ‖z x / (1 + z x)‖ₑ *
      ((1 + ENNReal.ofReal (A x)) * gammaProd V A x - ENNReal.ofReal (A x)) ≤
        ENNReal.ofReal (A x) := fun x ↦ by
    rw [hgamma x]
    have hz_eq : z x / (1 + z x) = (1 / 5 : ℂ) := by dsimp only [z]; norm_num
    rw [hz_eq]
    have hnorm5 : ‖(1 / 5 : ℂ)‖ₑ = ENNReal.ofReal (1 / 5) := by rw [← ofReal_norm]; norm_num
    rw [hnorm5]
    change ENNReal.ofReal (1 / 5) * ((1 + ENNReal.ofReal 1) * 2 - ENNReal.ofReal 1) ≤
      ENNReal.ofReal 1
    rw [ENNReal.ofReal_one]
    have h3 : (1 + (1 : ℝ≥0∞)) * 2 - 1 = ENNReal.ofReal 3 := by
      have h1 : (1 + (1 : ℝ≥0∞)) * 2 = 4 := by norm_num
      rw [h1, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_sub 4 zero_le_one]
      norm_num
    rw [h3, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hcond2 : ∀ x : Fin 2,
      ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) ≤ ENNReal.ofReal (α x) := fun x ↦ by
    rw [hgamma x]
    change ENNReal.ofReal 1 * (1 - (2 : ℝ≥0∞)⁻¹) ≤ ENNReal.ofReal 1
    rw [ENNReal.ofReal_one, one_mul]
    exact tsub_le_self
  have hfin_z : IsWeightFinite (fun x ↦ ‖z x‖) (Set.univ : Set (Fin 2)) :=
    isWeightFinite_of_finite (fun _ ↦ norm_nonneg _)
  have hfin_r : IsWeightFinite r (Set.univ : Set (Fin 2)) :=
    isWeightFinite_of_finite (fun x ↦ hp.r_nonneg x)
  refine ⟨V, z, r, α, A, isSimplePotential_fin2HardCorePot, fin2HardCorePot_dirac,
    fun _ ↦ by dsimp only [z]; norm_num, hp, fun _ ↦ zero_le_one, hcond1, hcond2,
    hfin_z, hfin_r, ?_⟩
  intro w
  let P₀ : Polymer (Fin 2) := ⟨Finset.univ, Finset.univ_nonempty⟩
  have hw_P0 : w P₀ = -(1 / 25 : ℂ) := by
    have hcard : 2 ≤ P₀.1.card := by simp [P₀]
    dsimp only [w]; rw [inducedPolymerWeight_apply]
    simp only [hcard, ↓reduceIte]
    change finsetPow (fun x ↦ z x / (1 + z x)) Finset.univ *
        ursellFun fin2HardCorePot (finsetConfig Finset.univ) = -(1 / 25 : ℂ)
    rw [finsetPow_def, Fin.prod_univ_two, ursellFun_fin2_univ]
    dsimp only [z]; norm_num
  have hw_other : ∀ P : Polymer (Fin 2), P ≠ P₀ → w P = 0 := fun P hne ↦ by
    dsimp only [w]; rw [inducedPolymerWeight_apply]
    split_ifs with hc
    · exfalso; apply hne; apply Subtype.ext
      have hle : P.1.card ≤ 2 := by simpa using Finset.card_le_univ P.1
      have heq : P.1.card = Fintype.card (Fin 2) := by rw [Fintype.card_fin]; lia
      exact Finset.eq_univ_of_card P.1 heq
    · rfl
  have hLHS : volPartitionFun V z Set.univ / (∏' x : (Set.univ : Set (Fin 2)), (1 + z x.1)) =
      (24 / 25 : ℂ) := by
    have hfac := volPartitionFun_finset_eq_prod_mul_polymerPartitionFun (z := z)
      isSimplePotential_fin2HardCorePot fin2HardCorePot_dirac
      (fun _ ↦ by dsimp only [z]; norm_num) (Finset.univ : Finset (Fin 2))
    rw [Finset.coe_univ] at hfac
    have htprod : ∏' x : (Set.univ : Set (Fin 2)), (1 + z x.1) =
        ∏ x : Fin 2, (1 + z x) := by
      rw [tprod_fintype]
      exact Finset.prod_bij (fun x _ ↦ x.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun x _ ↦ ⟨⟨x, Set.mem_univ x⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    have hnz : (∏ x : Fin 2, (1 + z x)) ≠ 0 := by
      rw [Fin.prod_univ_two]; dsimp only [z]; norm_num
    rw [htprod, hfac, mul_div_cancel_left₀ _ hnz]
    rw [← Finset.coe_univ, polymerPartitionFun_eq_sum_finset]
    let f : Finset (Polymer (Fin 2)) → ℂ := fun p ↦
      @ite _ ((p : Set (Polymer (Fin 2))).PairwiseDisjoint Subtype.val)
        (Classical.propDecidable _) (∏ P ∈ p, w P) 0
    have hzero : ∀ p ∈ (polymersInFinset (Finset.univ : Finset (Fin 2))).powerset,
        p ≠ ∅ → p ≠ {P₀} → f p = 0 := by
      intro p _ hp0 hpP0
      dsimp only [f]
      split_ifs with hpd
      · have hex : ∃ P ∈ p, P ≠ P₀ := by
          by_contra hall; push Not at hall
          rcases Finset.nonempty_iff_ne_empty.mpr hp0 with ⟨P, hPp⟩
          apply hpP0
          ext Q; simp only [Finset.mem_singleton]
          exact ⟨fun hQp ↦ hall Q hQp, fun hQ ↦ hQ ▸ (hall P hPp) ▸ hPp⟩
        rcases hex with ⟨P, hPp, hPne⟩
        exact Finset.prod_eq_zero hPp (hw_other P hPne)
      · rfl
    have hpair : ∑ p ∈ (polymersInFinset (Finset.univ : Finset (Fin 2))).powerset, f p =
        f ∅ + f {P₀} := by
      rw [← Finset.sum_pair (by simp : (∅ : Finset (Polymer (Fin 2))) ≠ {P₀})]
      symm
      refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_powerset.mpr (Finset.empty_subset _)
        · rw [Finset.mem_singleton.mp hp']
          exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
            (mem_polymersInFinset.mpr (Finset.subset_univ _)))
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hzero p hp hnot.1 hnot.2
    rw [show (∑ p ∈ (polymersInFinset (Finset.univ : Finset (Fin 2))).powerset,
        @ite _ ((p : Set (Polymer (Fin 2))).PairwiseDisjoint Subtype.val)
          (Classical.propDecidable _) (∏ P ∈ p, w P) 0) =
        ∑ p ∈ (polymersInFinset (Finset.univ : Finset (Fin 2))).powerset, f p from rfl, hpair]
    have hpd0 : ((∅ : Finset (Polymer (Fin 2))) : Set (Polymer (Fin 2))).PairwiseDisjoint
        Subtype.val := by simp
    have hpd1 : (({P₀} : Finset (Polymer (Fin 2))) : Set (Polymer (Fin 2))).PairwiseDisjoint
        Subtype.val := by simp
    dsimp only [f]
    simp only [hpd0, hpd1, ↓reduceIte, Finset.prod_empty, Finset.prod_singleton, hw_P0]
    norm_num
  have hRHS_sum : ∑' m : ℕ+, ((m : ℕ).factorial : ℂ)⁻¹ *
      ∑' Ps : Fin m → polymersIn (Set.univ : Set (Fin 2)),
        (∏ j : Fin m, w (Ps j).1) *
          ∑ g ∈ connectedGraphs (Fin m),
            ∏ e ∈ g, @ite _ (¬ HasCommonSite (fun j ↦ (Ps j).1) e)
              (Classical.propDecidable _) (-1 : ℂ) 0 = -(1 / 25 : ℂ) := by
    have hterm_ge2 : ∀ m : ℕ+, m ≠ 1 →
        ((m : ℕ).factorial : ℂ)⁻¹ *
          ∑' Ps : Fin m → polymersIn (Set.univ : Set (Fin 2)),
            (∏ j : Fin m, w (Ps j).1) *
              ∑ g ∈ connectedGraphs (Fin m),
                ∏ e ∈ g, @ite _ (¬ HasCommonSite (fun j ↦ (Ps j).1) e)
                  (Classical.propDecidable _) (-1 : ℂ) 0 = 0 := fun m hm1 ↦ by
      have hm2 : 2 ≤ (m : ℕ) := by
        have hpos : 0 < (m : ℕ) := m.pos
        have hne1 : (m : ℕ) ≠ 1 := fun h ↦ hm1 (PNat.eq h)
        lia
      have hinner : ∀ Ps : Fin m → polymersIn (Set.univ : Set (Fin 2)),
          (∏ j : Fin m, w (Ps j).1) *
            ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (¬ HasCommonSite (fun j ↦ (Ps j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0 = 0 := fun Ps ↦ by
        by_cases hall : ∀ j : Fin m, (Ps j).1 = P₀
        · have hgraph0 : ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (¬ HasCommonSite (fun j ↦ (Ps j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0 = 0 := by
            refine Finset.sum_eq_zero fun g hg ↦ ?_
            have hconn := (mem_connectedGraphs.mp hg).2
            let j0 : Fin m := ⟨0, by lia⟩
            let j1 : Fin m := ⟨1, by lia⟩
            have hne01 : j0 ≠ j1 := fun h ↦ by
              have hv := congrArg Fin.val h
              change (0 : ℕ) = 1 at hv; lia
            rcases hconn j0 j1 with ⟨p⟩
            have hex_e : ∀ {u v : Fin m} {G : SimpleGraph (Fin m)} (q : G.Walk u v),
                u ≠ v → ∃ w, G.Adj u w := fun q huv ↦ by
              cases q with
              | nil => exact absurd rfl huv
              | cons hadj _ => exact ⟨_, hadj⟩
            rcases hex_e p hne01 with ⟨w0, hadj⟩
            rcases primalSimpleGraph_adj.mp hadj with ⟨_, e, heg, _, _⟩
            refine Finset.prod_eq_zero heg ?_
            have hcs : HasCommonSite (fun j ↦ (Ps j).1) e := by
              rw [hasCommonSite_iff]
              refine ⟨0, fun j _ ↦ ?_⟩
              rw [hall j]; exact Finset.mem_univ 0
            exact ite_eq_right (fun hnot ↦ hnot hcs)
          rw [hgraph0, mul_zero]
        · push Not at hall
          rcases hall with ⟨j, hj⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (hw_other (Ps j).1 hj), zero_mul]
      rw [tsum_congr hinner, tsum_zero, mul_zero]
    rw [tsum_eq_single (1 : ℕ+) (fun m hm ↦ hterm_ge2 m hm)]
    have h1_val : ((1 : ℕ+).val.factorial : ℂ)⁻¹ = 1 := by simp
    rw [h1_val, one_mul]
    let Ps₀ : Fin (1 : ℕ+) → polymersIn (Set.univ : Set (Fin 2)) :=
      fun _ ↦ ⟨P₀, mem_polymersIn.mpr (Set.subset_univ _)⟩
    have hsub1 : Subsingleton (Fin (1 : ℕ+)) := by
      refine ⟨fun a b ↦ Fin.ext ?_⟩
      have ha : a.1 < 1 := a.2
      have hb : b.1 < 1 := b.2
      lia
    rw [tsum_eq_single Ps₀]
    · have hcg1 : connectedGraphs (Fin (1 : ℕ+)) = {∅} := by
        ext g; rw [mem_connectedGraphs, Finset.mem_singleton]
        refine ⟨fun ⟨hcard, _⟩ ↦ ?_,
          fun h ↦ h ▸ ⟨fun e he ↦ absurd he (Finset.notMem_empty e), ?_⟩⟩
        · by_contra hne
          rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, heg⟩
          have h2 : e.card = 2 := hcard e heg
          have hle : e.card ≤ 1 :=
            (Finset.card_le_univ e).trans (by rw [Fintype.card_fin, PNat.one_coe])
          lia
        · have : Subsingleton (Fin (1 : ℕ+)) := hsub1
          have : Nonempty (Fin (1 : ℕ+)) := ⟨0⟩
          exact SimpleGraph.Connected.of_subsingleton
      rw [hcg1, Finset.sum_singleton, Finset.prod_empty, mul_one,
        Finset.prod_eq_single (0 : Fin (1 : ℕ+)) (fun j _ hj ↦ absurd (hsub1.elim j 0) hj)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact hw_P0
    · intro Ps hne
      have hne0 : (Ps 0).1 ≠ P₀ := fun h ↦ hne (funext fun j ↦ by
        have hj0 : j = 0 := hsub1.elim j 0
        subst hj0; exact Subtype.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (1 : ℕ+))) (hw_other (Ps 0).1 hne0),
        zero_mul]
  rw [hLHS, hRHS_sum]
  intro heq
  have hre := congrArg Complex.re heq
  have hlhs_re : ((24 / 25 : ℂ)).re = (24 / 25 : ℝ) := by norm_num
  have hrhs_re : (Complex.exp (-(1 / 25 : ℂ))).re = Real.exp (-(1 / 25 : ℝ)) := by
    rw [show -(1 / 25 : ℂ) = ((-(1 / 25 : ℝ) : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  rw [hlhs_re, hrhs_re] at hre
  have hstrict : (24 / 25 : ℝ) < Real.exp (-(1 / 25 : ℝ)) := by
    have hlt := Real.add_one_lt_exp (show (-(1 / 25 : ℝ)) ≠ 0 by norm_num)
    linarith
  linarith

/-! ### 3. Joint Non-Vacuity Witnesses (Finite and Infinite 3-Body Lattice Gases) -/

private noncomputable def fin3ThreeBodyPot : Potential (Fin 3) := fun n ↦
  if n = 2 • diracConfig 0 ∨ n = 2 • diracConfig 1 ∨ n = 2 • diracConfig 2 ∨
      n = finsetConfig Finset.univ then ⊤ else 0

private lemma fin3ThreeBodyPot_dirac (x : Fin 3) : fin3ThreeBodyPot (diracConfig x) = 0 := by
  dsimp only [fin3ThreeBodyPot]
  have h1 : ∀ y : Fin 3, diracConfig x ≠ 2 • diracConfig y := fun y h ↦ by
    have := congrArg configCard h
    rw [configCard_diracConfig, two_smul, configCard_add, configCard_diracConfig] at this; lia
  have h3 : diracConfig x ≠ finsetConfig (Finset.univ : Finset (Fin 3)) := fun h ↦ by
    have := congrArg configCard h
    rw [configCard_diracConfig, configCard_finsetConfig, Finset.card_univ, Fintype.card_fin] at this
    lia
  simp [h1 0, h1 1, h1 2, h3]

private lemma fin3ThreeBodyPot_of_card_two {S : Finset (Fin 3)} (hS : S.card = 2) :
    fin3ThreeBodyPot (finsetConfig S) = 0 := by
  dsimp only [fin3ThreeBodyPot]
  have h1 : ∀ y : Fin 3, finsetConfig S ≠ 2 • diracConfig y := fun y h ↦ by
    have hy := congrArg (fun f : Fin 3 →₀ ℕ ↦ f y) h
    rw [finsetConfig_apply, two_smul, Finsupp.add_apply, diracConfig_apply_self] at hy
    split_ifs at hy; lia
  have h3 : finsetConfig S ≠ finsetConfig (Finset.univ : Finset (Fin 3)) := fun h ↦ by
    have hc := congrArg configCard h
    rw [configCard_finsetConfig, configCard_finsetConfig, Finset.card_univ, Fintype.card_fin] at hc
    lia
  simp [h1 0, h1 1, h1 2, h3]

private lemma isSimplePotential_fin3ThreeBodyPot : IsSimplePotential fin3ThreeBodyPot :=
  isSimplePotential_of_two_smul_eq_top fun x ↦ by fin_cases x <;> simp [fin3ThreeBodyPot]

/-- Non-vacuity witness on a finite 3-body hard-core lattice gas (`X = Fin 3`,
$V(\{0, 1, 2\}) = +\infty$, $V(S) = 0$ for all $|S| \le 2$ except $V(2 \delta_x) = +\infty$):
the model has a genuine 3-body interaction and jointly satisfies all hypotheses of Theorem 2.1,
Corollary 2.2, and Theorem 2.4 on $\Lambda = \mathrm{univ}$. -/
theorem witness_fin3_threeBody :
    ∃ (V : Potential (Fin 3)) (z : Fin 3 → ℂ) (r α A : Fin 3 → ℝ),
      IsSimplePotential V ∧
      (∀ x, V (diracConfig x) = 0) ∧
      V (finsetConfig Finset.univ) = ⊤ ∧
      (∀ x, z x ≠ -1) ∧
      IsDobrushinPair r α ∧
      (∀ x, 0 ≤ A x) ∧
      (∀ x, ‖z x‖ₑ * dobrushinProd V α x ≤ ENNReal.ofReal (r x)) ∧
      (∀ x, ‖z x / (1 + z x)‖ₑ *
        ((1 + ENNReal.ofReal (A x)) * gammaProd V A x - ENNReal.ofReal (A x)) ≤
          ENNReal.ofReal (A x)) ∧
      (∀ x, ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) ≤ ENNReal.ofReal (α x)) ∧
      IsWeightFinite (fun x ↦ ‖z x‖) (Set.univ : Set (Fin 3)) ∧
      IsWeightFinite r (Set.univ : Set (Fin 3)) := by
  classical
  let V : Potential (Fin 3) := fin3ThreeBodyPot
  let z : Fin 3 → ℂ := fun _ ↦ (1 / 4 : ℂ)
  let α : Fin 3 → ℝ := fun _ ↦ 1
  let r : Fin 3 → ℝ := dobrushinR α
  let A : Fin 3 → ℝ := fun _ ↦ 1
  have hp : IsDobrushinPair r α := isDobrushinPair_dobrushinR (fun _ ↦ zero_le_one)
  have hgamma : ∀ x : Fin 3, gammaProd V A x = 2 := fun x ↦ by
    rw [gammaProd_eq_tprod_of_one_le V (fun _ ↦ le_rfl) x]
    let u0 : {S : Finset (Fin 3) // x ∈ S ∧ S ≠ {x}} :=
      ⟨Finset.univ, Finset.mem_univ x, fun h ↦ by
        have hc := congrArg Finset.card h; simp at hc⟩
    rw [tprod_fintype, Finset.prod_eq_single u0 _ (fun h ↦ absurd (Finset.mem_univ u0) h)]
    · have htop : V (finsetConfig (Finset.univ : Finset (Fin 3))) = ⊤ := by
        simp [V, fin3ThreeBodyPot]
      dsimp only [u0, A]
      rw [mayerFun_apply, htop, expNeg_top, zero_sub, eNorm_neg, eNorm_one, ENNReal.ofReal_one,
        finsetPow_def, Finset.prod_const_one, mul_one]
      norm_num
    · intro S _ hne
      have hcard2 : S.1.card = 2 := by
        have hle : S.1.card ≤ 3 := by simpa using Finset.card_le_univ S.1
        have hne3 : S.1.card ≠ 3 := fun h3 ↦ hne (Subtype.ext (Finset.eq_univ_of_card S.1
          (by simpa using h3)))
        have hpos : 1 ≤ S.1.card := Finset.card_pos.mpr ⟨x, S.2.1⟩
        have hne1 : S.1.card ≠ 1 := fun h1 ↦ by
          rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
          have hxy : x = y := Finset.mem_singleton.mp (hy ▸ S.2.1)
          exact S.2.2 (hxy ▸ hy)
        lia
      dsimp only [V]
      rw [mayerFun_apply, fin3ThreeBodyPot_of_card_two hcard2, expNeg_zero, sub_self, eNorm_zero,
        zero_mul, add_zero]
  have hDS : ∀ x : Fin 3, ‖z x‖ₑ * dobrushinProd V α x ≤ ENNReal.ofReal (r x) := fun x ↦ by
    rw [dobrushinProd_eq_gammaProd_of_diracConfig_zero V α x (fin3ThreeBodyPot_dirac x)]
    change ‖(1 / 4 : ℂ)‖ₑ * gammaProd V A x ≤ ENNReal.ofReal (dobrushinR α x)
    rw [hgamma x, dobrushinR_apply, ← ofReal_norm]
    have hnorm : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    rw [hnorm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [α]; norm_num)
  have hcond1 : ∀ x : Fin 3, ‖z x / (1 + z x)‖ₑ *
      ((1 + ENNReal.ofReal (A x)) * gammaProd V A x - ENNReal.ofReal (A x)) ≤
        ENNReal.ofReal (A x) := fun x ↦ by
    rw [hgamma x]
    have hz_eq : z x / (1 + z x) = (1 / 5 : ℂ) := by dsimp only [z]; norm_num
    rw [hz_eq, ← ofReal_norm]
    have hnorm5 : ‖(1 / 5 : ℂ)‖ = (1 / 5 : ℝ) := by norm_num
    rw [hnorm5]
    change ENNReal.ofReal (1 / 5) * ((1 + ENNReal.ofReal 1) * 2 - ENNReal.ofReal 1) ≤
      ENNReal.ofReal 1
    rw [ENNReal.ofReal_one]
    have h3 : (1 + (1 : ℝ≥0∞)) * 2 - 1 = ENNReal.ofReal 3 := by
      have h1 : (1 + (1 : ℝ≥0∞)) * 2 = 4 := by norm_num
      rw [h1, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_sub 4 zero_le_one]
      norm_num
    rw [h3, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hcond2 : ∀ x : Fin 3,
      ENNReal.ofReal (A x) * (1 - (gammaProd V A x)⁻¹) ≤ ENNReal.ofReal (α x) := fun x ↦ by
    rw [hgamma x]
    change ENNReal.ofReal 1 * (1 - (2 : ℝ≥0∞)⁻¹) ≤ ENNReal.ofReal 1
    rw [ENNReal.ofReal_one, one_mul]
    exact tsub_le_self
  refine ⟨V, z, r, α, A, isSimplePotential_fin3ThreeBodyPot, fin3ThreeBodyPot_dirac,
    by simp [V, fin3ThreeBodyPot], fun _ ↦ by dsimp only [z]; norm_num, hp,
    fun _ ↦ zero_le_one, hDS, hcond1, hcond2,
    isWeightFinite_of_finite (fun _ ↦ norm_nonneg _),
    isWeightFinite_of_finite (fun x ↦ hp.r_nonneg x)⟩

private noncomputable def natThreeBodyPot : Potential ℕ := fun n ↦
  @ite _ (∃ x : ℕ, n = 2 • diracConfig x) (Classical.propDecidable _) ⊤
    (if n = finsetConfig ({0, 1, 2} : Finset ℕ) then ((1 / 10 : ℝ) : ℂ) else 0)

private lemma natThreeBodyPot_dirac (x : ℕ) : natThreeBodyPot (diracConfig x) = 0 := by
  dsimp only [natThreeBodyPot]
  have h1 : ¬ ∃ y : ℕ, diracConfig x = 2 • diracConfig y := fun ⟨y, h⟩ ↦ by
    have hc := congrArg configCard h
    rw [configCard_diracConfig, two_smul, configCard_add, configCard_diracConfig] at hc; lia
  have h2 : diracConfig x ≠ finsetConfig ({0, 1, 2} : Finset ℕ) := fun h ↦ by
    have hc := congrArg configCard h
    rw [configCard_diracConfig, configCard_finsetConfig] at hc
    norm_num at hc
  simp [h1, h2]

private lemma isSimplePotential_natThreeBodyPot : IsSimplePotential natThreeBodyPot :=
  isSimplePotential_of_two_smul_eq_top fun x ↦ by
    dsimp only [natThreeBodyPot]
    have hex : ∃ y : ℕ, (2 : ℕ) • diracConfig x = 2 • diracConfig y := ⟨x, rfl⟩
    simp only [hex, ↓reduceIte]

private lemma natThreeBodyPot_finsetConfig (S : Finset ℕ) :
    natThreeBodyPot (finsetConfig S) =
      if S = {0, 1, 2} then ((1 / 10 : ℝ) : ℂ) else 0 := by
  dsimp only [natThreeBodyPot]
  have hno2 : ¬ ∃ y : ℕ, finsetConfig S = 2 • diracConfig y := fun ⟨y, h⟩ ↦ by
    have hy := congrArg (fun f : ℕ →₀ ℕ ↦ f y) h
    rw [finsetConfig_apply, two_smul, Finsupp.add_apply, diracConfig_apply_self] at hy
    split_ifs at hy; lia
  simp only [hno2, ↓reduceIte]
  by_cases hS : S = {0, 1, 2}
  · simp [hS]
  · have hne : finsetConfig S ≠ finsetConfig ({0, 1, 2} : Finset ℕ) := fun h ↦ hS <| by
      ext y
      have hy := congrArg (fun f : ℕ →₀ ℕ ↦ f y) h
      rw [finsetConfig_apply, finsetConfig_apply] at hy
      by_cases h1 : y ∈ S <;> by_cases h2 : y ∈ ({0, 1, 2} : Finset ℕ) <;> simp_all
    simp [hS, hne]

/-- Non-vacuity witness on the countably infinite lattice `X = ℕ`: a simple lattice gas with
a non-trivial finite 3-body interaction $V(\{0, 1, 2\}) = 1/10$, decaying activities
$z(n) = 2^{-(n + 4)}$, constant $A \equiv 1$, and decaying Dobrushin parameters
$\alpha(n) = 2^{-(n + 1)}$, jointly satisfying all hypotheses of Theorem 2.1, Corollary 2.2,
Theorem 2.4, and Corollary 2.5 on the full infinite volume $\Lambda = \mathrm{univ}$. -/
theorem witness_nat_infiniteLattice_threeBody :
    ∃ (V : Potential ℕ) (z : ℕ → ℂ) (r α A : ℕ → ℝ),
      IsSimplePotential V ∧
      (∀ x, V (diracConfig x) = 0) ∧
      V (finsetConfig ({0, 1, 2} : Finset ℕ)) = ((1 / 10 : ℝ) : ℂ) ∧
      (∀ x, z x ≠ -1) ∧
      IsDobrushinPair r α ∧
      (∀ x, 1 ≤ A x) ∧
      (∀ x, ‖z x‖ₑ * dobrushinProd V α x ≤ ENNReal.ofReal (r x)) ∧
      (∀ x, ‖z x / (1 + z x)‖ₑ *
        ((1 + ENNReal.ofReal (A x)) *
          expENNReal (potentialNormSite V A x / ENNReal.ofReal (A x)) - ENNReal.ofReal (A x)) ≤
          ENNReal.ofReal (A x)) ∧
      (∀ x, ENNReal.ofReal (A x) *
        (1 - expNegENNReal (potentialNormSite V A x / ENNReal.ofReal (A x))) ≤
          ENNReal.ofReal (α x)) ∧
      IsWeightFinite (fun x ↦ ‖z x‖) (Set.univ : Set ℕ) ∧
      IsWeightFinite r (Set.univ : Set ℕ) := by
  classical
  let V : Potential ℕ := natThreeBodyPot
  let z : ℕ → ℂ := fun n ↦ (((1 / 2 : ℝ) ^ (n + 4) : ℝ) : ℂ)
  let α : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  let r : ℕ → ℝ := dobrushinR α
  let A : ℕ → ℝ := fun _ ↦ 1
  have hα_nn : ∀ n : ℕ, 0 ≤ α n := fun n ↦ by dsimp only [α]; positivity
  have hp : IsDobrushinPair r α := isDobrushinPair_dobrushinR hα_nn
  have hnorm_z : ∀ n : ℕ, ‖z n‖ = (1 / 2 : ℝ) ^ (n + 4) := fun n ↦ by
    dsimp only [z]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz_ne_neg1 : ∀ n : ℕ, z n ≠ -1 := fun n h ↦ by
    have hre := congrArg Complex.re h
    dsimp only [z] at hre
    rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 4) := by positivity
    linarith
  have hD_le : ∀ n : ℕ, potentialNormSite V A n ≤
      if n ∈ ({0, 1, 2} : Finset ℕ) then ENNReal.ofReal (1 / 10) else 0 := fun n ↦ by
    rw [potentialNormSite_def]
    by_cases hn : n ∈ ({0, 1, 2} : Finset ℕ)
    · simp only [hn, ↓reduceIte]
      let u0 : {S : Finset ℕ // n ∈ S ∧ S ≠ {n}} :=
        ⟨{0, 1, 2}, hn, fun h ↦ by
          have hc := congrArg Finset.card h
          norm_num at hc⟩
      rw [tsum_eq_single u0]
      · dsimp only [u0, V, A]
        rw [natThreeBodyPot_finsetConfig]; simp only [↓reduceIte]
        rw [potentialAbs_coe, finsetPow_def, ENNReal.ofReal_one, Finset.prod_const_one, mul_one,
          ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      · intro S hne
        have hSne : S.1 ≠ {0, 1, 2} := fun h ↦ hne (Subtype.ext h)
        dsimp only [V]
        rw [natThreeBodyPot_finsetConfig]; simp only [hSne, ↓reduceIte]
        change potentialAbs ((0 : ℂ) : WithTop ℂ) * _ = 0
        rw [potentialAbs_coe, eNorm_zero, zero_mul]
    · simp only [hn, ↓reduceIte]
      have hall0 : ∀ S : {S : Finset ℕ // n ∈ S ∧ S ≠ {n}},
          potentialAbs (V (finsetConfig S.1)) *
            finsetPow (fun y ↦ ENNReal.ofReal (A y)) S.1 = 0 := fun S ↦ by
        have hSne : S.1 ≠ {0, 1, 2} := fun h ↦ hn (h ▸ S.2.1)
        dsimp only [V]
        rw [natThreeBodyPot_finsetConfig]; simp only [hSne, ↓reduceIte]
        change potentialAbs ((0 : ℂ) : WithTop ℂ) * _ = 0
        rw [potentialAbs_coe, eNorm_zero, zero_mul]
      simp [hall0]
  have hgamma_le_two : ∀ n : ℕ, gammaProd V α n ≤ 2 := fun n ↦ by
    have hle1 : gammaProd V α n ≤ gammaProd V A n := by
      rw [gammaProd_def, gammaProd_def]
      refine (multipliable_dobrushinFactor V α n).tprod_le_tprod (fun S ↦ ?_)
        (multipliable_dobrushinFactor V A n)
      rw [dobrushinFactor_def, dobrushinFactor_def]
      refine max_le_max le_rfl (Finset.sup_mono_fun fun T _ ↦ ?_)
      gcongr
      rw [finsetPow_def, finsetPow_def]
      refine Finset.prod_le_prod fun y _ ↦ ENNReal.ofReal_le_ofReal ?_
      dsimp only [α, A]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    refine hle1.trans ((gammaProd_le_expENNReal_potentialNormSite V (fun _ ↦ le_rfl) n).trans ?_)
    have hdiv_le : potentialNormSite V A n / ENNReal.ofReal (A n) ≤ ENNReal.ofReal (1 / 10) := by
      change potentialNormSite V A n / ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 / 10)
      rw [ENNReal.ofReal_one, div_one]
      refine (hD_le n).trans ?_
      split_ifs
      · exact le_rfl
      · exact zero_le
    refine (expENNReal_mono_ee hdiv_le).trans ?_
    have hexp10 : expENNReal (ENNReal.ofReal (1 / 10)) = ENNReal.ofReal (Real.exp (1 / 10)) := by
      change expENNReal ((Real.toNNReal (1 / 10) : ℝ≥0) : ℝ≥0∞) = _
      rw [expENNReal_coe, Real.coe_toNNReal _ (by norm_num)]
    rw [hexp10, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Real.exp_bound (x := (1 / 10 : ℝ)) (n := 1) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one] at h1
    linarith [(abs_le.mp h1).2]
  have hDS : ∀ n : ℕ, ‖z n‖ₑ * dobrushinProd V α n ≤ ENNReal.ofReal (r n) := fun n ↦ by
    rw [dobrushinProd_eq_gammaProd_of_diracConfig_zero V α n (natThreeBodyPot_dirac n),
      ← ofReal_norm, hnorm_z n]
    refine (mul_le_mul_right (hgamma_le_two n) _).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [r]
    rw [dobrushinR_apply]
    dsimp only [α]
    have hα_le1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdenom_pos : 0 < 1 + (1 / 2 : ℝ) ^ (n + 1) := by positivity
    rw [le_div_iff₀ hdenom_pos]
    have hpow : (1 / 2 : ℝ) ^ (n + 4) * 2 = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
      rw [show n + 4 = (n + 1) + 3 by lia, pow_add]; ring
    rw [hpow]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 1)]
  have hcond1 : ∀ n : ℕ, ‖z n / (1 + z n)‖ₑ *
      ((1 + ENNReal.ofReal (A n)) *
        expENNReal (potentialNormSite V A n / ENNReal.ofReal (A n)) - ENNReal.ofReal (A n)) ≤
      ENNReal.ofReal (A n) := fun n ↦ by
    have hdiv_le : potentialNormSite V A n / ENNReal.ofReal (A n) ≤ ENNReal.ofReal (1 / 10) := by
      change potentialNormSite V A n / ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 / 10)
      rw [ENNReal.ofReal_one, div_one]
      refine (hD_le n).trans ?_
      split_ifs
      · exact le_rfl
      · exact zero_le
    have hexp_le2 : expENNReal (potentialNormSite V A n / ENNReal.ofReal (A n)) ≤ 2 := by
      refine (expENNReal_mono_ee hdiv_le).trans ?_
      have hexp10 : expENNReal (ENNReal.ofReal (1 / 10)) = ENNReal.ofReal (Real.exp (1 / 10)) := by
        change expENNReal ((Real.toNNReal (1 / 10) : ℝ≥0) : ℝ≥0∞) = _
        rw [expENNReal_coe, Real.coe_toNNReal _ (by norm_num)]
      rw [hexp10, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := Real.exp_bound (x := (1 / 10 : ℝ)) (n := 1) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one] at h1
      linarith [(abs_le.mp h1).2]
    have hz_frac_le : ‖z n / (1 + z n)‖ₑ ≤ ENNReal.ofReal (1 / 16) := by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hre : 1 + (1 / 2 : ℝ) ^ (n + 4) ≥ 1 := by
        linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (n + 4)]
      have h1z : 1 + z n = ((1 + (1 / 2 : ℝ) ^ (n + 4) : ℝ) : ℂ) := by
        dsimp only [z]; push_cast; rfl
      rw [norm_div, h1z, hnorm_z n, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) ^ (n + 4) / (1 + (1 / 2 : ℝ) ^ (n + 4))
          ≤ (1 / 2 : ℝ) ^ (n + 4) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hre
        _ = (1 / 2 : ℝ) ^ (n + 4) := div_one _
        _ ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
        _ = 1 / 16 := by norm_num
    have hfac_le3 : (1 + ENNReal.ofReal (A n)) *
        expENNReal (potentialNormSite V A n / ENNReal.ofReal (A n)) - ENNReal.ofReal (A n) ≤
        ENNReal.ofReal 3 := by
      have hexp_le2' : expENNReal (potentialNormSite V A n / 1) ≤ 2 := by
        simpa [A] using hexp_le2
      change (1 + ENNReal.ofReal 1) *
        expENNReal (potentialNormSite V A n / ENNReal.ofReal 1) - ENNReal.ofReal 1 ≤
        ENNReal.ofReal 3
      rw [ENNReal.ofReal_one]
      refine (tsub_le_tsub_right (mul_le_mul_right hexp_le2' _) 1).trans ?_
      have h3 : (1 + (1 : ℝ≥0∞)) * 2 - 1 = ENNReal.ofReal 3 := by
        have h1 : (1 + (1 : ℝ≥0∞)) * 2 = 4 := by norm_num
        rw [h1, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_sub 4 zero_le_one]
        norm_num
      exact le_of_eq h3
    refine (mul_le_mul' hz_frac_le hfac_le3).trans ?_
    change ENNReal.ofReal (1 / 16) * ENNReal.ofReal 3 ≤ ENNReal.ofReal 1
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hcond2 : ∀ n : ℕ, ENNReal.ofReal (A n) *
      (1 - expNegENNReal (potentialNormSite V A n / ENNReal.ofReal (A n))) ≤
      ENNReal.ofReal (α n) := fun n ↦ by
    change ENNReal.ofReal 1 *
      (1 - expNegENNReal (potentialNormSite V A n / ENNReal.ofReal 1)) ≤ ENNReal.ofReal (α n)
    rw [ENNReal.ofReal_one, one_mul, div_one]
    by_cases hn : n ∈ ({0, 1, 2} : Finset ℕ)
    · have hD_le10 : potentialNormSite V A n ≤ ENNReal.ofReal (1 / 10) := by
        simpa [hn] using hD_le n
      have hneg_ge : ENNReal.ofReal (Real.exp (-(1 / 10 : ℝ))) ≤
          expNegENNReal (potentialNormSite V A n) := by
        have hmon : expNegENNReal (ENNReal.ofReal (1 / 10)) ≤
            expNegENNReal (potentialNormSite V A n) := by
          rw [← inv_expENNReal, ← inv_expENNReal]
          exact ENNReal.inv_le_inv.mpr (expENNReal_mono_ee hD_le10)
        have hcoe : expNegENNReal (ENNReal.ofReal (1 / 10)) =
            ENNReal.ofReal (Real.exp (-(1 / 10 : ℝ))) := by
          change expNegENNReal ((Real.toNNReal (1 / 10) : ℝ≥0) : ℝ≥0∞) = _
          rw [expNegENNReal_coe, Real.coe_toNNReal _ (by norm_num)]
        exact hcoe ▸ hmon
      refine (tsub_le_tsub_left hneg_ge 1).trans ?_
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
        ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_ge : 1 - (1 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      have hα_ge : (1 / 8 : ℝ) ≤ α n := by
        have hn2 : n ≤ 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn
          lia
        dsimp only [α]
        calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (2 + 1) := by norm_num
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
      linarith
    · have hD0 : potentialNormSite V A n = 0 := nonpos_iff_eq_zero.mp (by simpa [hn] using hD_le n)
      rw [hD0]
      have h0 : expNegENNReal 0 = 1 := by
        rw [← ENNReal.coe_zero, expNegENNReal_coe]; simp
      rw [h0, tsub_self]
      exact zero_le
  have hfin_z : IsWeightFinite (fun n ↦ ‖z n‖) (Set.univ : Set ℕ) := by
    rw [isWeightFinite_iff_summable (fun _ _ ↦ norm_nonneg _)]
    have hs : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 4)) :=
      (summable_geometric_two.comp_injective (add_left_injective 4)).congr fun n ↦ by
        simp [one_div]
    exact (hs.subtype _).congr fun n ↦ (hnorm_z n.1).symm
  have hfin_r : IsWeightFinite r (Set.univ : Set ℕ) := by
    rw [isWeightFinite_iff_summable (fun n _ ↦ hp.r_nonneg n)]
    have hs_α : Summable α :=
      (summable_geometric_two.comp_injective (add_left_injective 1)).congr fun n ↦ by
        dsimp only [α]; simp [one_div]
    have hs_r : Summable r := Summable.of_nonneg_of_le (fun n ↦ hp.r_nonneg n)
      (fun n ↦ by
        dsimp only [r]
        rw [dobrushinR_apply]
        exact div_le_self (hα_nn n) (by linarith [hα_nn n])) hs_α
    exact hs_r.subtype _
  exact ⟨V, z, r, α, A, isSimplePotential_natThreeBodyPot, natThreeBodyPot_dirac,
    by dsimp only [V]; rw [natThreeBodyPot_finsetConfig]; simp only [↓reduceIte],
    hz_ne_neg1, hp, fun _ ↦ le_rfl, hDS, hcond1, hcond2, hfin_z, hfin_r⟩

end Papers.arxiv_2606_29404
