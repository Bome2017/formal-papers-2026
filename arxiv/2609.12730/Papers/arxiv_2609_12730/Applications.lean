module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12730.Defs
public import Papers.arxiv_2609_12730.HilbertSeries

import Papers.arxiv_2609_12730.CutSets
import Papers.arxiv_2609_12730.DeterminantalHilbert
import Papers.arxiv_2609_12730.JoinHilbertSeries
import Papers.arxiv_2609_12730.PathCycle
import Papers.arxiv_2609_12730.PrimaryMultiplicity

/-!
# Applications: Krull Dimension and Multiplicity of Multifan and Wheel Graphs

Formalizes Section 5 (`arx-corrected.tex` lines 561–568, 594–622, 651–692) under standard Lean
axioms:

* Disjoint path unions $\bigsqcup_{i=1}^r P_{n_i}$: `hilbertSeries_disjointPaths`,
  `krullDimQuotient_disjointPaths`, `hilbertCoeff_zero_disjointPaths_eq_prod`, and
  `hilbertCoeff_zero_disjointPaths`.
* **Theorem 5.2** (Multifan graphs $M_{n_1, \ldots, n_r}$ for $m \ge 3$, $r \ge 2$, $n_i \ge 1$):
  `krullDimQuotient_multifan` and `hilbertCoeff_zero_multifan`.
* **Remark 5.3** (Preservation of $e_0$ upon deleting the apex despite $\mathrm{fcdeg} = 0$):
  `deleteVertexMultifanApexIso` and `remark_multifan_deleteVertex_apex`.
* **Theorem 5.5** (Wheel graphs $W_{n+1} = C_n * \{v\}$ for $m \ge 3$, $n \ge 4$):
  `wheelExceptionSet`, `krullDimQuotient_wheelGraph`, `hilbertCoeff_zero_wheelGraph_of_notMem`,
  and `hilbertCoeff_zero_wheelGraph`.

## Main declarations

* `Papers.«arxiv-2609.12730».hilbertSeries_disjointPaths`,
  `Papers.«arxiv-2609.12730».krullDimQuotient_disjointPaths`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_zero_disjointPaths_eq_prod`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_zero_disjointPaths`
* `Papers.«arxiv-2609.12730».krullDimQuotient_multifan`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_zero_multifan`
* `Papers.«arxiv-2609.12730».deleteVertexMultifanApexIso`,
  `Papers.«arxiv-2609.12730».remark_multifan_deleteVertex_apex`
* `Papers.«arxiv-2609.12730».wheelExceptionSet`,
  `Papers.«arxiv-2609.12730».krullDimQuotient_wheelGraph`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_zero_wheelGraph_of_notMem`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_zero_wheelGraph`

## Source correspondence

* Section 5.1 (`arx-corrected.tex` lines 563–566, 594–617): `hilbertSeries_disjointPaths`,
  `krullDimQuotient_disjointPaths`, `hilbertCoeff_zero_disjointPaths`,
  `krullDimQuotient_multifan`, `hilbertCoeff_zero_multifan`, `remark_multifan_deleteVertex_apex`.
* Section 5.2 (`arx-corrected.tex` lines 618–622, 651–692): `wheelExceptionSet`,
  `krullDimQuotient_wheelGraph`, `hilbertCoeff_zero_wheelGraph_of_notMem`,
  `hilbertCoeff_zero_wheelGraph`.
-/

public section

namespace Papers.arxiv_2609_12730

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Join-with-a-vertex reduction and isomorphism helpers -/

section JoinUnitAndIsoHelpers

private lemma ne_top_genBinomEdgeIdeal_app (K : Type*) [Field K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) : genBinomEdgeIdeal K m G ≠ ⊤ :=
  Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m G)

private lemma hilbertCoeff_genBinomEdgeIdeal_iso_local (K : Type*) [Field K] (m : ℕ)
    {V V' : Type*} [Finite V] [Finite V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (j : ℕ) :
    hilbertCoeff K (genBinomEdgeIdeal K m G) j =
      hilbertCoeff K (genBinomEdgeIdeal K m G') j := by
  have hmul := hilbertSeries_mul_one_sub_pow_hilbertNumerator K
    (isHomogeneous_genBinomEdgeIdeal K m G) (ne_top_genBinomEdgeIdeal_app K m G)
  rw [hilbertSeries_genBinomEdgeIdeal_iso K m e, krullDimQuotient_genBinomEdgeIdeal_iso K m e]
    at hmul
  have hpos := one_le_eval_one_hilbertNumerator K
    (isHomogeneous_genBinomEdgeIdeal K m G) (ne_top_genBinomEdgeIdeal_app K m G)
  have hnum := (krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K
    (isHomogeneous_genBinomEdgeIdeal K m G') (ne_top_genBinomEdgeIdeal_app K m G')
    hmul (by omega)).2
  rw [hilbertCoeff_def, hilbertCoeff_def, hnum]

private lemma hilbertSeries_mul_one_sub_pow_of_le (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤) {D : ℕ}
    (hD : krullDimQuotient K I ≤ D) :
    hilbertSeries K I * (1 - PowerSeries.X) ^ D =
      (((1 - Polynomial.X) ^ (D - krullDimQuotient K I) * hilbertNumerator K I : Polynomial ℤ) :
        PowerSeries ℤ) := by
  have hexp : D = krullDimQuotient K I + (D - krullDimQuotient K I) := by omega
  conv_lhs =>
    rw [hexp, pow_add, ← mul_assoc, hilbertSeries_mul_one_sub_pow_hilbertNumerator K hI hI_ne]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X]
  ring

private lemma join_unit_krullDimQuotient_and_hilbertCoeff_zero (K : Type*) [Field K] {m : ℕ}
    (hm : 1 ≤ m) {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    krullDimQuotient K (genBinomEdgeIdeal K m (H.join (⊤ : SimpleGraph Unit))) =
        max (krullDimQuotient K (genBinomEdgeIdeal K m H)) (m + Fintype.card V) ∧
      hilbertCoeff K (genBinomEdgeIdeal K m (H.join (⊤ : SimpleGraph Unit))) 0 =
        if m + Fintype.card V < krullDimQuotient K (genBinomEdgeIdeal K m H) then
          hilbertCoeff K (genBinomEdgeIdeal K m H) 0
        else if krullDimQuotient K (genBinomEdgeIdeal K m H) = m + Fintype.card V then
          hilbertCoeff K (genBinomEdgeIdeal K m H) 0 +
            hilbertCoeff K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Unit))) 0
        else
          hilbertCoeff K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Unit))) 0 := by
  let G := H.join (⊤ : SimpleGraph Unit)
  let I_G := genBinomEdgeIdeal K m G
  let I_H := genBinomEdgeIdeal K m H
  let I₁ := genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Unit))
  let I₀ := genBinomEdgeIdeal K m (⊤ : SimpleGraph V)
  let d := krullDimQuotient K I_H
  let M := m + Fintype.card V
  change krullDimQuotient K I_G = max d M ∧
    hilbertCoeff K I_G 0 =
      if M < d then hilbertCoeff K I_H 0
      else if d = M then hilbertCoeff K I_H 0 + hilbertCoeff K I₁ 0
      else hilbertCoeff K I₁ 0
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hd₁ : krullDimQuotient K I₁ = M := by
    dsimp only [I₁, M]
    rw [krullDimQuotient_genBinomEdgeIdeal_top K hm (V ⊕ Unit), Fintype.card_sum,
      Fintype.card_unit]
    omega
  have hd₀ : krullDimQuotient K I₀ = M - 1 := by
    dsimp only [I₀, M]
    exact krullDimQuotient_genBinomEdgeIdeal_top K hm V
  have hG_hom := isHomogeneous_genBinomEdgeIdeal K m G
  have hH_hom := isHomogeneous_genBinomEdgeIdeal K m H
  have h₁_hom := isHomogeneous_genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Unit))
  have h₀_hom := isHomogeneous_genBinomEdgeIdeal K m (⊤ : SimpleGraph V)
  have hG_ne := ne_top_genBinomEdgeIdeal_app K m G
  have hH_ne := ne_top_genBinomEdgeIdeal_app K m H
  have h₁_ne := ne_top_genBinomEdgeIdeal_app K m (⊤ : SimpleGraph (V ⊕ Unit))
  have h₀_ne := ne_top_genBinomEdgeIdeal_app K m (⊤ : SimpleGraph V)
  let Q_H := hilbertNumerator K I_H
  let Q₁ := hilbertNumerator K I₁
  let Q₀ := hilbertNumerator K I₀
  have hQH_pos : 1 ≤ Q_H.eval 1 := one_le_eval_one_hilbertNumerator K hH_hom hH_ne
  have hQ₁_pos : 1 ≤ Q₁.eval 1 := one_le_eval_one_hilbertNumerator K h₁_hom h₁_ne
  have hser :
      hilbertSeries K I_G = hilbertSeries K I_H + hilbertSeries K I₁ - hilbertSeries K I₀ :=
    hilbertSeries_join_unit K m H
  have extract (D : ℕ) (hDd : d ≤ D) (hDM : M ≤ D) (Qmain R : Polynomial ℤ)
      (hmain : Qmain.eval 1 ≠ 0)
      (hmul : ((1 - Polynomial.X) ^ (D - d) * Q_H + (1 - Polynomial.X) ^ (D - M) * Q₁ -
          (1 - Polynomial.X) ^ (D - (M - 1)) * Q₀ : Polynomial ℤ) =
        Qmain + (1 - Polynomial.X) ^ 1 * R) :
      krullDimQuotient K I_G = D ∧ hilbertCoeff K I_G 0 = Qmain.eval 1 := by
    have hpow : hilbertSeries K I_G * (1 - PowerSeries.X) ^ D =
        ((Qmain + (1 - Polynomial.X) ^ 1 * R : Polynomial ℤ) : PowerSeries ℤ) := by
      rw [hser, sub_mul, add_mul,
        hilbertSeries_mul_one_sub_pow_of_le K hH_hom hH_ne hDd,
        hilbertSeries_mul_one_sub_pow_of_le K h₁_hom h₁_ne (hd₁ ▸ hDM),
        hilbertSeries_mul_one_sub_pow_of_le K h₀_hom h₀_ne (hd₀ ▸ (by omega : M - 1 ≤ D)),
        hd₁, hd₀, ← Polynomial.coe_add, ← Polynomial.coe_sub, hmul]
    obtain ⟨hdim, _, hcoeff⟩ :=
      hilbertCoeff_eq_of_mul_one_sub_pow_eq_add_pow_mul K hG_hom hG_ne le_rfl hpow hmain
    exact ⟨hdim, by simpa [Polynomial.taylor_coeff_zero] using hcoeff 0 zero_lt_one⟩
  rcases lt_trichotomy d M with hdM | hdM | hMd
  · have hk₁ : M - d = 1 + (M - d - 1) := by omega
    have hk₀ : M - (M - 1) = 1 := by omega
    obtain ⟨hdim, hcoeff⟩ := extract M hdM.le le_rfl Q₁
      ((1 - Polynomial.X) ^ (M - d - 1) * Q_H - Q₀) (by omega) (by
        conv_lhs => rw [hk₁, Nat.sub_self, hk₀, pow_add, pow_zero, one_mul]
        ring)
    refine ⟨hdim.trans (max_eq_right hdM.le).symm, ?_⟩
    simp only [show ¬ M < d by omega, show d ≠ M by omega, ite_false]
    rw [hcoeff, hilbertCoeff_zero_eq_eval_one]
  · have hk₀ : M - (M - 1) = 1 := by omega
    obtain ⟨hdim, hcoeff⟩ := extract M hdM.le le_rfl (Q_H + Q₁) (-Q₀)
      (by rw [Polynomial.eval_add]; omega) (by
        conv_lhs => rw [hdM, Nat.sub_self, hk₀, pow_zero, one_mul]
        ring)
    refine ⟨hdim.trans (by rw [hdM, max_self]), ?_⟩
    simp only [hdM, Nat.lt_irrefl, ite_false, ite_true]
    rw [hcoeff, Polynomial.eval_add, hilbertCoeff_zero_eq_eval_one, hilbertCoeff_zero_eq_eval_one]
  · have hk₁ : d - M = 1 + (d - M - 1) := by omega
    have hk₀ : d - (M - 1) = 1 + (d - (M - 1) - 1) := by omega
    obtain ⟨hdim, hcoeff⟩ := extract d le_rfl hMd.le Q_H
      ((1 - Polynomial.X) ^ (d - M - 1) * Q₁ - (1 - Polynomial.X) ^ (d - (M - 1) - 1) * Q₀)
      (by omega) (by
        conv_lhs => rw [Nat.sub_self, pow_zero, one_mul, hk₁, hk₀, pow_add, pow_add]
        ring)
    refine ⟨hdim.trans (max_eq_left hMd.le).symm, ?_⟩
    simp only [hMd, ite_true]
    rw [hcoeff, hilbertCoeff_zero_eq_eval_one]

end JoinUnitAndIsoHelpers

/-! ### Disjoint path unions -/

section DisjointPaths

private def disjointPathsSuccIso {r : ℕ} (n : Fin (r + 1) → ℕ) :
    disjointPaths (fun i : Fin r ↦ n i.castSucc) ⊕g SimpleGraph.pathGraph (n (Fin.last r)) ≃g
      disjointPaths n where
  toEquiv :=
    { toFun := fun | .inl ⟨i, a⟩ => ⟨i.castSucc, a⟩ | .inr b => ⟨Fin.last r, b⟩
      invFun := fun ⟨i, x⟩ ↦ Fin.lastCases (fun b ↦ Sum.inr b) (fun j a ↦ Sum.inl ⟨j, a⟩) i x
      left_inv := fun x ↦ by rcases x with ⟨i, a⟩ | b <;> simp
      right_inv := fun ⟨i, x⟩ ↦ by induction i using Fin.lastCases <;> simp }
  map_rel_iff' {x y} := by
    rcases x with ⟨i, a⟩ | a <;> rcases y with ⟨j, b⟩ | b
    · by_cases hij : i = j
      · subst hij; simp
      · have hij' : (i.castSucc : Fin (r + 1)) ≠ j.castSucc := Fin.castSucc_inj.ne.mpr hij
        simp [hij, hij']
    · simp [(Fin.castSucc_lt_last i).ne]
    · simp [(Fin.castSucc_lt_last j).ne.symm]
    · simp

private lemma genBinomEdgeIdeal_disjointPaths_zero (K : Type*) [CommRing K] (m : ℕ)
    (n : Fin 0 → ℕ) : genBinomEdgeIdeal K m (disjointPaths n) = ⊥ := by
  rw [genBinomEdgeIdeal_eq_span, Ideal.span_eq_bot]
  rintro _ ⟨_, _, ⟨i, _⟩, _⟩
  exact Fin.elim0 i

/-- Hilbert series of a disjoint union of path graphs $\bigsqcup_{i=1}^r P_{n_i}$. -/
theorem hilbertSeries_disjointPaths (K : Type*) [Field K] (m : ℕ) {r : ℕ} (n : Fin r → ℕ) :
    hilbertSeries K (genBinomEdgeIdeal K m (disjointPaths n)) =
      ∏ i : Fin r, hilbertSeries K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph (n i))) := by
  induction r with
  | zero =>
    have _ : IsEmpty (Fin m × Σ i : Fin 0, Fin (n i)) := ⟨fun ⟨_, ⟨i, _⟩⟩ ↦ Fin.elim0 i⟩
    let _ := Fintype.ofFinite (Fin m × Σ i : Fin 0, Fin (n i))
    rw [genBinomEdgeIdeal_disjointPaths_zero, hilbertSeries_bot, Fintype.card_eq_zero,
      PowerSeries.invOneSubPow_zero, Units.val_one, Fin.prod_univ_zero]
  | succ r ih =>
    rw [hilbertSeries_genBinomEdgeIdeal_iso K m (disjointPathsSuccIso n).symm,
      hilbertSeries_genBinomEdgeIdeal_sum, ih, Fin.prod_univ_castSucc]

/-- Krull dimension of $S / J_{m, \bigsqcup_{i=1}^r P_{n_i}}$. -/
theorem krullDimQuotient_disjointPaths (K : Type*) [Field K] (m : ℕ) {r : ℕ} (n : Fin r → ℕ) :
    krullDimQuotient K (genBinomEdgeIdeal K m (disjointPaths n)) =
      ∑ i : Fin r, krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph (n i))) := by
  induction r with
  | zero =>
    have _ : IsEmpty (Fin m × Σ i : Fin 0, Fin (n i)) := ⟨fun ⟨_, ⟨i, _⟩⟩ ↦ Fin.elim0 i⟩
    let _ := Fintype.ofFinite (Fin m × Σ i : Fin 0, Fin (n i))
    rw [genBinomEdgeIdeal_disjointPaths_zero, krullDimQuotient_bot, Fintype.card_eq_zero,
      Fin.sum_univ_zero]
  | succ r ih =>
    rw [krullDimQuotient_genBinomEdgeIdeal_iso K m (disjointPathsSuccIso n).symm,
      krullDimQuotient_genBinomEdgeIdeal_sum, ih, Fin.sum_univ_castSucc]

/-- Product-of-paths formula for the multiplicity $e_0(S / J_{m, \bigsqcup_{i=1}^r P_{n_i}})$. -/
theorem hilbertCoeff_zero_disjointPaths_eq_prod (K : Type*) [Field K] (m : ℕ) {r : ℕ}
    (n : Fin r → ℕ) :
    hilbertCoeff K (genBinomEdgeIdeal K m (disjointPaths n)) 0 =
      ∏ i : Fin r, hilbertCoeff K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph (n i))) 0 := by
  induction r with
  | zero =>
    have _ : IsEmpty (Fin m × Σ i : Fin 0, Fin (n i)) := ⟨fun ⟨_, ⟨i, _⟩⟩ ↦ Fin.elim0 i⟩
    let _ := Fintype.ofFinite (Fin m × Σ i : Fin 0, Fin (n i))
    rw [genBinomEdgeIdeal_disjointPaths_zero, hilbertCoeff_bot,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Fin.prod_univ_zero]
  | succ r ih =>
    rw [hilbertCoeff_genBinomEdgeIdeal_iso_local K m (disjointPathsSuccIso n).symm,
      hilbertCoeff_zero_genBinomEdgeIdeal_sum, ih, Fin.prod_univ_castSucc]

/-- Explicit multiplicity of a disjoint union of path graphs (`3 ≤ m`, `∀ i, 1 ≤ n i`):
$e_0(S / J_{m, \bigsqcup_{i=1}^r P_{n_i}}) = \prod_{n_i \text{ even}} \frac{m n_i}{2}$. -/
theorem hilbertCoeff_zero_disjointPaths (K : Type*) [Field K] {m r : ℕ} (hm : 3 ≤ m)
    {n : Fin r → ℕ} (hn : ∀ i, 1 ≤ n i) :
    hilbertCoeff K (genBinomEdgeIdeal K m (disjointPaths n)) 0 =
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ Even (n i)), ((m * n i / 2 : ℕ) : ℤ) := by
  rw [hilbertCoeff_zero_disjointPaths_eq_prod]
  simp_rw [hilbertCoeff_zero_pathGraph K hm (hn _), Finset.prod_filter]

end DisjointPaths

/-! ### Multifan graphs (Theorem 5.2 and Remark 5.3) -/

section Multifan

private lemma n_add_m_sub_one_le_krullDimQuotient_pathGraph (K : Type*) [Field K] {m n : ℕ}
    (hm : 3 ≤ m) (hn : 1 ≤ n) :
    n + (m - 1) ≤ krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph n)) := by
  rw [krullDimQuotient_pathGraph K hm hn]
  split_ifs with hev
  · obtain ⟨k, rfl⟩ := hev
    rw [show (k + k) / 2 = k by omega]
    have hkm : (k - 1) * m + m = k * m := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hle : (k - 1) * 2 ≤ (k - 1) * m := Nat.mul_le_mul_left (k - 1) (by omega)
    omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.succ_mul]
    have hle : k * 2 ≤ k * m := Nat.mul_le_mul_left k (by omega)
    omega

private lemma add_card_lt_krullDimQuotient_disjointPaths (K : Type*) [Field K] {m r : ℕ}
    (hm : 3 ≤ m) (hr : 2 ≤ r) {n : Fin r → ℕ} (hn : ∀ i, 1 ≤ n i) :
    m + Fintype.card (Σ i : Fin r, Fin (n i)) <
      krullDimQuotient K (genBinomEdgeIdeal K m (disjointPaths n)) := by
  rw [Fintype.card_sigma, krullDimQuotient_disjointPaths]
  simp_rw [Fintype.card_fin]
  have hsum : ∑ i : Fin r, (n i + (m - 1)) ≤
      ∑ i : Fin r, krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph (n i))) :=
    Finset.sum_le_sum fun i _ ↦ n_add_m_sub_one_le_krullDimQuotient_pathGraph K hm (hn i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  have hmul : 2 * (m - 1) ≤ r * (m - 1) := Nat.mul_le_mul_right (m - 1) hr
  omega

/-- **Theorem 5.2 (1)**: Krull dimension of the multifan graph $M_{n_1, \ldots, n_r}$ (`3 ≤ m`,
`2 ≤ r`, `∀ i, 1 ≤ n i`). -/
theorem krullDimQuotient_multifan (K : Type*) [Field K] {m r : ℕ} (hm : 3 ≤ m) (hr : 2 ≤ r)
    {n : Fin r → ℕ} (hn : ∀ i, 1 ≤ n i) :
    krullDimQuotient K (genBinomEdgeIdeal K m (multifan n)) =
      ∑ i : Fin r, krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph (n i))) := by
  have _ : Nonempty (Σ i : Fin r, Fin (n i)) :=
    ⟨⟨⟨0, by omega⟩, ⟨0, by have := hn ⟨0, by omega⟩; omega⟩⟩⟩
  have hiso : (⊤ : SimpleGraph Unit).join (disjointPaths n) ≃g
      (disjointPaths n).join (⊤ : SimpleGraph Unit) := SimpleGraph.Iso.joinComm
  have hlt := add_card_lt_krullDimQuotient_disjointPaths K hm hr hn
  obtain ⟨hdim, _⟩ := join_unit_krullDimQuotient_and_hilbertCoeff_zero K (by omega : 1 ≤ m)
    (disjointPaths n)
  rw [multifan_def, krullDimQuotient_genBinomEdgeIdeal_iso K m hiso, hdim, max_eq_left hlt.le,
    krullDimQuotient_disjointPaths]

/-- **Theorem 5.2 (2)**: Multiplicity of the multifan graph $M_{n_1, \ldots, n_r}$ (`3 ≤ m`,
`2 ≤ r`, `∀ i, 1 ≤ n i`). -/
theorem hilbertCoeff_zero_multifan (K : Type*) [Field K] {m r : ℕ} (hm : 3 ≤ m) (hr : 2 ≤ r)
    {n : Fin r → ℕ} (hn : ∀ i, 1 ≤ n i) :
    hilbertCoeff K (genBinomEdgeIdeal K m (multifan n)) 0 =
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ Even (n i)), ((m * n i / 2 : ℕ) : ℤ) := by
  have _ : Nonempty (Σ i : Fin r, Fin (n i)) :=
    ⟨⟨⟨0, by omega⟩, ⟨0, by have := hn ⟨0, by omega⟩; omega⟩⟩⟩
  have hiso : (⊤ : SimpleGraph Unit).join (disjointPaths n) ≃g
      (disjointPaths n).join (⊤ : SimpleGraph Unit) := SimpleGraph.Iso.joinComm
  have hlt := add_card_lt_krullDimQuotient_disjointPaths K hm hr hn
  obtain ⟨_, hcoeff⟩ := join_unit_krullDimQuotient_and_hilbertCoeff_zero K (by omega : 1 ≤ m)
    (disjointPaths n)
  rw [multifan_def, hilbertCoeff_genBinomEdgeIdeal_iso_local K m hiso, hcoeff,
    ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, hilbertCoeff_zero_disjointPaths K hm hn]

/-- Deleting the apex vertex `.inl ()` from `multifan n` yields a graph isomorphic to
`disjointPaths n`. -/
def deleteVertexMultifanApexIso {r : ℕ} (n : Fin r → ℕ) :
    deleteVertex (multifan n) (Sum.inl ()) ≃g disjointPaths n where
  toEquiv :=
    { toFun := fun | ⟨.inl (), h⟩ => (h rfl).elim | ⟨.inr x, _⟩ => x
      invFun := fun x ↦ ⟨.inr x, Sum.inr_ne_inl⟩
      left_inv := fun | ⟨.inl (), h⟩ => (h rfl).elim | ⟨.inr _, _⟩ => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {a b} := by
    rcases a with ⟨⟨⟩ | x, ha⟩ <;> rcases b with ⟨⟨⟩ | y, hb⟩ <;>
      first | exact (ha rfl).elim | exact (hb rfl).elim | simp

@[simp]
theorem deleteVertexMultifanApexIso_apply {r : ℕ} (n : Fin r → ℕ)
    (x : Σ i : Fin r, Fin (n i)) (hx : (Sum.inr x : Unit ⊕ Σ i : Fin r, Fin (n i)) ≠ .inl ()) :
    deleteVertexMultifanApexIso n ⟨.inr x, hx⟩ = x := by rfl

@[simp]
theorem deleteVertexMultifanApexIso_symm_apply {r : ℕ} (n : Fin r → ℕ)
    (x : Σ i : Fin r, Fin (n i)) :
    (deleteVertexMultifanApexIso n).symm x = ⟨.inr x, Sum.inr_ne_inl⟩ := by rfl

/-- **Remark 5.3**: For $M_{n_1, \ldots, n_r}$ with $m \ge 3$, $r \ge 2$, and $n_i \ge 3$, the
apex vertex `.inl ()` has $\mathrm{fcdeg} = 0$, yet
$e_0(S/J_{m, G}) = e_0(S/J_{m, G \setminus v})$. -/
theorem remark_multifan_deleteVertex_apex (K : Type*) [Field K] {m r : ℕ} (hm : 3 ≤ m)
    (hr : 2 ≤ r) {n : Fin r → ℕ} (hn : ∀ i, 3 ≤ n i) :
    fcdeg (multifan n) (Sum.inl ()) = 0 ∧
      hilbertCoeff K (genBinomEdgeIdeal K m (multifan n)) 0 =
        hilbertCoeff K (genBinomEdgeIdeal K m (deleteVertex (multifan n) (Sum.inl ()))) 0 := by
  have hn1 : ∀ i, 1 ≤ n i := fun i ↦ by have := hn i; omega
  refine ⟨fcdeg_multifan_inl_eq_zero hr hn, ?_⟩
  rw [hilbertCoeff_zero_multifan K hm hr hn1,
    hilbertCoeff_genBinomEdgeIdeal_iso_local K m (deleteVertexMultifanApexIso n),
    hilbertCoeff_zero_disjointPaths K hm hn1]

end Multifan

/-! ### Wheel graphs (Theorem 5.5) -/

section WheelGraph

/-- The six exceptional parameter pairs $(m, n)$ in Theorem 5.5 for wheel graphs $W_{n+1}$. -/
def wheelExceptionSet : Finset (ℕ × ℕ) :=
  {(3, 4), (3, 5), (3, 6), (3, 7), (4, 4), (4, 5)}

theorem wheelExceptionSet_def :
    wheelExceptionSet = {(3, 4), (3, 5), (3, 6), (3, 7), (4, 4), (4, 5)} := by rfl

@[simp]
theorem mem_wheelExceptionSet_iff (p : ℕ × ℕ) :
    p ∈ wheelExceptionSet ↔
      p = (3, 4) ∨ p = (3, 5) ∨ p = (3, 6) ∨ p = (3, 7) ∨ p = (4, 4) ∨ p = (4, 5) := by
  simp [wheelExceptionSet_def]

private lemma add_le_krullDimQuotient_cycleGraph_of_ne (K : Type*) [Field K] {m n : ℕ}
    (hm : 3 ≤ m) (hn : 4 ≤ n) (h34 : ¬ (m = 3 ∧ n = 4)) (h35 : ¬ (m = 3 ∧ n = 5)) :
    m + n ≤ krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.cycleGraph n)) := by
  rw [krullDimQuotient_cycleGraph K hm hn]
  split_ifs with hev
  · obtain ⟨k, rfl⟩ := hev
    rw [show m * (k + k) = m * k * 2 by ring, Nat.mul_div_cancel _ (by omega)]
    have hmk : m * 2 + m * (k - 2) = m * k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : 2 ≤ k)]
    by_cases hm3 : m = 3
    · subst hm3; omega
    · have hle : 4 * (k - 2) ≤ m * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
      omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
    rw [show 2 * k + 1 - 1 = k * 2 by omega, show m * (k * 2) = m * k * 2 by ring,
      Nat.mul_div_cancel _ (by omega)]
    have hmk : m * 2 + m * (k - 2) = m * k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : 2 ≤ k)]
    by_cases hm3 : m = 3
    · subst hm3; omega
    · have hle : 4 * (k - 2) ≤ m * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
      omega

private lemma add_lt_krullDimQuotient_cycleGraph_of_notMem (K : Type*) [Field K] {m n : ℕ}
    (hm : 3 ≤ m) (hn : 4 ≤ n) (hA : (m, n) ∉ wheelExceptionSet) :
    m + n < krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.cycleGraph n)) := by
  rw [mem_wheelExceptionSet_iff] at hA
  rw [krullDimQuotient_cycleGraph K hm hn]
  split_ifs with hev
  · obtain ⟨k, rfl⟩ := hev
    rw [show m * (k + k) = m * k * 2 by ring, Nat.mul_div_cancel _ (by omega)]
    have hmk : m * 2 + m * (k - 2) = m * k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : 2 ≤ k)]
    by_cases hm3 : m = 3
    · subst hm3
      have h4 : k + k ≠ 4 := fun h ↦ hA (.inl (Prod.ext rfl h))
      have h6 : k + k ≠ 6 := fun h ↦ hA (.inr (.inr (.inl (Prod.ext rfl h))))
      omega
    · by_cases hm4 : m = 4
      · subst hm4
        have h4 : k + k ≠ 4 := fun h ↦ hA (.inr (.inr (.inr (.inr (.inl (Prod.ext rfl h))))))
        omega
      · have hle : 5 * (k - 2) ≤ m * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
        omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
    rw [show 2 * k + 1 - 1 = k * 2 by omega, show m * (k * 2) = m * k * 2 by ring,
      Nat.mul_div_cancel _ (by omega)]
    have hmk : m * 2 + m * (k - 2) = m * k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : 2 ≤ k)]
    by_cases hm3 : m = 3
    · subst hm3
      have h5 : 2 * k + 1 ≠ 5 := fun h ↦ hA (.inr (.inl (Prod.ext rfl h)))
      have h7 : 2 * k + 1 ≠ 7 := fun h ↦ hA (.inr (.inr (.inr (.inl (Prod.ext rfl h)))))
      omega
    · by_cases hm4 : m = 4
      · subst hm4
        have h5 : 2 * k + 1 ≠ 5 := fun h ↦ hA (.inr (.inr (.inr (.inr (.inr (Prod.ext rfl h))))))
        omega
      · have hle : 5 * (k - 2) ≤ m * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
        omega

/-- **Theorem 5.5 (1)**: Krull dimension of the wheel graph $W_{n+1} = C_n * \{v\}$ (`3 ≤ m`,
`4 ≤ n`). -/
theorem krullDimQuotient_wheelGraph (K : Type*) [Field K] {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    krullDimQuotient K (genBinomEdgeIdeal K m (wheelGraph n)) =
      if m = 3 ∧ n = 4 then 7
      else if m = 3 ∧ n = 5 then 8
      else if Even n then m * n / 2 else m * (n - 1) / 2 + 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hdim, _⟩ := join_unit_krullDimQuotient_and_hilbertCoeff_zero K (by omega : 1 ≤ m)
    (SimpleGraph.cycleGraph n)
  rw [wheelGraph_def, hdim, Fintype.card_fin]
  by_cases h34 : m = 3 ∧ n = 4
  · obtain ⟨rfl, rfl⟩ := h34
    rw [krullDimQuotient_cycleGraph K (by omega) (by omega)]
    decide
  · by_cases h35 : m = 3 ∧ n = 5
    · obtain ⟨rfl, rfl⟩ := h35
      rw [krullDimQuotient_cycleGraph K (by omega) (by omega)]
      decide
    · have hle := add_le_krullDimQuotient_cycleGraph_of_ne K hm hn h34 h35
      rw [max_eq_left hle, krullDimQuotient_cycleGraph K hm hn]
      simp only [h34, h35, ite_false]

/-- Generic case of **Theorem 5.5 (2)**: when `(m, n) ∉ wheelExceptionSet`, the multiplicity of
$W_{n+1}$ coincides with that of $C_n$. -/
theorem hilbertCoeff_zero_wheelGraph_of_notMem (K : Type*) [Field K] {m n : ℕ} (hm : 3 ≤ m)
    (hn : 4 ≤ n) (hA : (m, n) ∉ wheelExceptionSet) :
    hilbertCoeff K (genBinomEdgeIdeal K m (wheelGraph n)) 0 =
      if Even n then 2 else ((m * n : ℕ) : ℤ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, hcoeff⟩ := join_unit_krullDimQuotient_and_hilbertCoeff_zero K (by omega : 1 ≤ m)
    (SimpleGraph.cycleGraph n)
  have hlt := add_lt_krullDimQuotient_cycleGraph_of_notMem K hm hn hA
  rw [mem_wheelExceptionSet_iff] at hA
  have h34 : ¬ (m = 3 ∧ n = 4) := fun h ↦ hA (.inl (Prod.ext h.1 h.2))
  have h35 : ¬ (m = 3 ∧ n = 5) := fun h ↦ hA (.inr (.inl (Prod.ext h.1 h.2)))
  rw [wheelGraph_def, hcoeff, Fintype.card_fin, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
    hilbertCoeff_zero_cycleGraph K hm hn]
  simp only [h34, h35, ite_false]

private lemma hilbertCoeff_zero_wheelGraph_eq_add_top (K : Type*) [Field K] {m n : ℕ}
    (hm : 3 ≤ m) (hn : 4 ≤ n)
    (heq : krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.cycleGraph n)) = m + n) :
    hilbertCoeff K (genBinomEdgeIdeal K m (wheelGraph n)) 0 =
      hilbertCoeff K (genBinomEdgeIdeal K m (SimpleGraph.cycleGraph n)) 0 +
        ((m + n - 1).choose (m - 1) : ℤ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, hcoeff⟩ := join_unit_krullDimQuotient_and_hilbertCoeff_zero K (by omega : 1 ≤ m)
    (SimpleGraph.cycleGraph n)
  rw [wheelGraph_def, hcoeff, Fintype.card_fin, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr fun h ↦ (h heq).elim,
    hilbertCoeff_zero_genBinomEdgeIdeal_top K (by omega : 1 ≤ m) (Fin n ⊕ Unit),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    show m + (n + 1) - 2 = m + n - 1 by omega]

/-- **Theorem 5.5 (2)**: Multiplicity $e_0(S / J_{m, W_{n+1}})$ for $m \ge 3$ and $n \ge 4$. -/
theorem hilbertCoeff_zero_wheelGraph (K : Type*) [Field K] {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    hilbertCoeff K (genBinomEdgeIdeal K m (wheelGraph n)) 0 =
      if m = 3 ∧ n = 4 then 15
      else if m = 3 ∧ n = 5 then 21
      else if m = 3 ∧ n = 6 then 30
      else if m = 3 ∧ n = 7 then 57
      else if m = 4 ∧ n = 4 then 37
      else if m = 4 ∧ n = 5 then 76
      else if Even n then 2 else ((m * n : ℕ) : ℤ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_cases hA : (m, n) ∈ wheelExceptionSet
  · have hlt_case {m₀ n₀ : ℕ} (hm₀ : m = m₀) (hn₀ : n = n₀)
        (hgt : krullDimQuotient K (genBinomEdgeIdeal K m₀ (SimpleGraph.cycleGraph n₀)) <
          m₀ + n₀) :
        hilbertCoeff K (genBinomEdgeIdeal K m (wheelGraph n)) 0 =
          ((m₀ + n₀ - 1).choose (m₀ - 1) : ℤ) := by
      subst hm₀; subst hn₀
      obtain ⟨_, hcoeff⟩ := join_unit_krullDimQuotient_and_hilbertCoeff_zero K (by omega : 1 ≤ m)
        (SimpleGraph.cycleGraph n)
      rw [wheelGraph_def, hcoeff, Fintype.card_fin, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega),
        hilbertCoeff_zero_genBinomEdgeIdeal_top K (by omega : 1 ≤ m) (Fin n ⊕ Unit),
        Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
        show m + (n + 1) - 2 = m + n - 1 by omega]
    rw [mem_wheelExceptionSet_iff] at hA
    rcases hA with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · rw [hlt_case rfl rfl (by rw [krullDimQuotient_cycleGraph K (by omega) (by omega)]; decide)]
      decide
    · rw [hlt_case rfl rfl (by rw [krullDimQuotient_cycleGraph K (by omega) (by omega)]; decide)]
      decide
    all_goals
      rw [hilbertCoeff_zero_wheelGraph_eq_add_top K hm hn
          (by rw [krullDimQuotient_cycleGraph K (by omega) (by omega)]; decide),
        hilbertCoeff_zero_cycleGraph K hm hn]
      decide
  · rw [hilbertCoeff_zero_wheelGraph_of_notMem K hm hn hA]
    rw [mem_wheelExceptionSet_iff] at hA
    simp only [not_or, Prod.mk.injEq] at hA
    rcases hA with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [h1, h2, h3, h4, h5, h6, ite_false]

end WheelGraph

end Papers.arxiv_2609_12730
