module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.BootstrapAlgorithm
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric

/-!
# Classification of `(p, q, 0)` Fracton QBP Bootstrap Solutions

Formalizes the classification of `(p, q, 0)` QBP solutions over arbitrary classical linear codes
(`arXiv:2601.22363v1`, `QBP20260129.tex:249-253, 265`) under standard Lean axioms:
1. `elemSym_mul_of_card_eq` and `mem_solSpace_zero_iff`;
2. `fractonBranch`, `solSpaceEquivSingleParityCheckCode` (`TauCeti.singleParityCheckCode`),
   `finrank_solSpace_zero = q`, and `q` independent pivot generators `δ^{i₀} + δ^j`;
3. Johnson-graph reduction (`SimpleGraph.johnsonGraph`, `preconnected_johnsonGraph`) giving
   `solSpace p q 0 I = redSpace p q 0 I` and `Subsingleton (primSpace p q 0 I)` for `q + 1 < |I|`;
4. canonical `(p, q, 0)` fork complex `fractonQBPComplex` and `Z`-stabilizer completeness.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Module SimpleGraph QuantumCoding

/-! ### 1. Polynomial Multiplication Identity and Solution Space Characterization -/

private lemma polyCoeff_smul {p : ℕ} (r : ZMod 2) (ξ : PolyAlg p) (S : Finset (Fin p)) :
    polyCoeff (r • ξ) S = r * polyCoeff ξ S := by simp [polyCoeff_def]

private lemma polyCoeff_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PolyAlg p)
    (S : Finset (Fin p)) : polyCoeff (∑ i ∈ s, f i) S = ∑ i ∈ s, polyCoeff (f i) S := by
  rw [polyCoeff_def, ← Module.Basis.coord_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [polyCoeff_def]

private lemma zmod2_add_self_poly {p : ℕ} (x : PolyAlg p) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

private lemma zmod2_add_cancel_poly {p : ℕ} (x y z : PolyAlg p) : (x + y) + (y + z) = x + z := by
  rw [add_assoc, ← add_assoc y y z, zmod2_add_self_poly, zero_add]

private lemma monomial_ne_zero {p : ℕ} (S : Finset (Fin p)) : monomial S ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun ξ ↦ polyCoeff ξ S) h0
  rw [polyCoeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, polyCoeff_zero] at hc
  exact one_ne_zero hc

/-- Expansion of `ξ ∈ polySubspace I d` in the monomial basis of `I.powersetCard d`. -/
theorem poly_eq_sum_powersetCard_of_mem_polySubspace {p d : ℕ} {I : Finset (Fin p)}
    {ξ : PolyAlg p} (hξ : ξ ∈ polySubspace I d) :
    ξ = ∑ T ∈ I.powersetCard d, polyCoeff ξ T • monomial T := by
  obtain ⟨hsupp, hgrad⟩ := (mem_polySubspace_iff I d ξ).mp hξ
  have hsub : polySupp ξ ⊆ I.powersetCard d := fun T hT ↦ Finset.mem_powersetCard.mpr
    ⟨(mem_supportSubalg_iff I ξ).mp hsupp T hT, (mem_polyGrade_iff d ξ).mp hgrad T hT⟩
  conv_lhs => rw [poly_eq_sum_polySupp ξ, Finset.sum_congr rfl fun T hT ↦ by
    rw [← one_smul (ZMod 2) (monomial T), ← (mem_polySupp_iff_eq_one ξ T).mp hT]]
  exact Finset.sum_subset hsub fun T _ hT ↦ by
    rw [not_not.mp ((mem_polySupp_iff ξ T).not.mp hT), zero_smul]

/-- Multiplying `elemSym I q` by `monomial T` (`T ∈ I.powersetCard (I.card - q)`) yields
`monomial I` when `q ≤ I.card`. -/
theorem elemSym_mul_monomial_of_mem_powersetCard {p q : ℕ} {I T : Finset (Fin p)}
    (hq : q ≤ I.card) (hT : T ∈ I.powersetCard (I.card - q)) :
    elemSym I q * monomial T = monomial I := by
  classical
  rcases Finset.mem_powersetCard.mp hT with ⟨hTI, hTcard⟩
  have hS₀_card : (I \ T).card = q := by rw [Finset.card_sdiff_of_subset hTI, hTcard]; omega
  rw [elemSym_def, Finset.sum_mul, Finset.sum_eq_single (I \ T)]
  · rw [monomial_mul, ite_eq_left_iff.mpr fun h ↦ absurd disjoint_sdiff_self_left h,
      Finset.sdiff_union_of_subset hTI]
  · intro S hS hne; rcases Finset.mem_powersetCard.mp hS with ⟨hSI, hScard⟩
    have hndisj : ¬ Disjoint S T := fun hd ↦ hne <| Finset.eq_of_subset_of_card_le
      (Finset.subset_sdiff.mpr ⟨hSI, hd⟩) (by rw [hS₀_card, hScard])
    rw [monomial_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hndisj]
  · exact fun habs ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hS₀_card⟩) habs

/-- **Fundamental `(p, q, 0)` multiplication identity** for `ξ ∈ polySubspace I (I.card - q)`. -/
theorem elemSym_mul_of_card_eq {p q : ℕ} {I : Finset (Fin p)} (hq : q ≤ I.card)
    {ξ : PolyAlg p} (hξ : ξ ∈ polySubspace I (I.card - q)) :
    elemSym I q * ξ = (∑ T ∈ I.powersetCard (I.card - q), polyCoeff ξ T) • monomial I := by
  conv_lhs => rw [poly_eq_sum_powersetCard_of_mem_polySubspace hξ, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun T hT ↦ by
    rw [mul_smul_comm, elemSym_mul_monomial_of_mem_powersetCard hq hT], ← Finset.sum_smul]

/-- Characterization of `solSpace p q 0 I` (`q < I.card`) by zero coefficient sum. -/
theorem mem_solSpace_zero_iff {p q : ℕ} {I : Finset (Fin p)} (hI : q < I.card) (ξ : PolyAlg p) :
    ξ ∈ solSpace p q 0 I ↔ ξ ∈ polySubspace I (I.card - q) ∧
      ∑ T ∈ I.powersetCard (I.card - q), polyCoeff ξ T = 0 := by
  rw [mem_solSpace_iff, tauPoly_eq_elemSym, Nat.sub_zero]
  exact and_congr_right fun hξ ↦ by
    rw [elemSym_mul_of_card_eq hI.le hξ, smul_eq_zero, or_iff_left (monomial_ne_zero I)]

/-! ### 2. Minimal Support `t = q + 1`: `singleParityCheckCode` and `q` Pivot Generators -/

private lemma sum_powersetCard_one {p : ℕ} {M : Type*} [AddCommMonoid M]
    (I : Finset (Fin p)) (f : Finset (Fin p) → M) :
    ∑ T ∈ I.powersetCard 1, f T = ∑ i : I, f {i.1} := by
  rw [Finset.powersetCard_one, Finset.sum_map]; exact (Finset.sum_attach I fun x ↦ f {x}).symm

private lemma polyCoeff_delta_singleton {p : ℕ} (i j : Fin p) :
    polyCoeff (delta p i) {j} = if i = j then 1 else 0 := by
  rw [← monomial_singleton, polyCoeff_monomial]
  exact if_congr ⟨fun h ↦ Finset.singleton_injective h, fun h ↦ h ▸ rfl⟩ rfl rfl

private lemma polyCoeff_sum_delta {p : ℕ} (I : Finset (Fin p)) (c : I → ZMod 2) (j : I) :
    polyCoeff (∑ i : I, c i • delta p i.1) {j.1} = c j := by
  rw [polyCoeff_sum, Finset.sum_eq_single j]
  · simp [polyCoeff_smul, polyCoeff_delta_singleton]
  · intro i _ hij; simp [polyCoeff_smul, polyCoeff_delta_singleton, Subtype.coe_injective.ne hij]
  · exact fun hm ↦ absurd (Finset.mem_univ j) hm

private lemma elemSym_mul_delta_of_card_eq {p q : ℕ} {I : Finset (Fin p)}
    (hI : I.card = q + 1) {a : Fin p} (ha : a ∈ I) : elemSym I q * delta p a = monomial I := by
  rw [← monomial_singleton]
  exact elemSym_mul_monomial_of_mem_powersetCard (by omega)
    (Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr ha, by rw [hI]; simp⟩)

/-- Canonical `(p, q, 0)` bootstrap branch `δ^a + δ^b` on support `I` (`I.card = q + 1`). -/
noncomputable def fractonBranch {p q : ℕ} {I : Finset (Fin p)} (hI : I.card = q + 1)
    {a b : Fin p} (ha : a ∈ I) (hb : b ∈ I) : BootstrapBranch p q 0 where
  support := I
  poly := delta p a + delta p b
  support_card_gt := by omega
  mem_supportSubalg := Submodule.add_mem _
    (by simpa using (monomial_mem_supportSubalg_iff I {a}).mpr (Finset.singleton_subset_iff.mpr ha))
    (by simpa using (monomial_mem_supportSubalg_iff I {b}).mpr (Finset.singleton_subset_iff.mpr hb))
  mem_polyGrade := (show I.card - q = 1 by omega) ▸ Submodule.add_mem _
    (by simpa using monomial_mem_polyGrade ({a} : Finset (Fin p)))
    (by simpa using monomial_mem_polyGrade ({b} : Finset (Fin p)))
  bootstrap_eq := by
    rw [restrictPoly_qbpBoundary1Poly, Nat.sub_zero, mul_add,
      elemSym_mul_delta_of_card_eq hI ha, elemSym_mul_delta_of_card_eq hI hb, zmod2_add_self_poly]

/-- Support of `fractonBranch hI ha hb` is `I`. -/
@[simp, grind =]
theorem fractonBranch_support {p q : ℕ} {I : Finset (Fin p)} (hI : I.card = q + 1)
    {a b : Fin p} (ha : a ∈ I) (hb : b ∈ I) : (fractonBranch hI ha hb).support = I := (rfl)

/-- Polynomial of `fractonBranch hI ha hb` is `delta p a + delta p b`. -/
@[simp, grind =]
theorem fractonBranch_poly {p q : ℕ} {I : Finset (Fin p)} (hI : I.card = q + 1)
    {a b : Fin p} (ha : a ∈ I) (hb : b ∈ I) :
    (fractonBranch hI ha hb).poly = delta p a + delta p b := (rfl)

/-- Every `fractonBranch hI ha hb` defines a solution in `solSpace p q 0 I`. -/
theorem fractonBranch_mem_solSpace {p q : ℕ} {I : Finset (Fin p)} (hI : I.card = q + 1)
    {a b : Fin p} (ha : a ∈ I) (hb : b ∈ I) :
    (fractonBranch hI ha hb).poly ∈ solSpace p q 0 I :=
  (mem_solSpace_iff_isBootstrapSolution (by omega) _).mpr
    (fractonBranch hI ha hb).isBootstrapSolution

/-- Linear equivalence between `solSpace p q 0 I` (`I.card = q + 1`) and
`TauCeti.singleParityCheckCode (ZMod 2) I`. -/
noncomputable def solSpaceEquivSingleParityCheckCode {p q : ℕ} {I : Finset (Fin p)}
    (hI : I.card = q + 1) :
    solSpace p q 0 I ≃ₗ[ZMod 2] TauCeti.singleParityCheckCode (ZMod 2) I where
  toFun ξ := ⟨fun i : I ↦ polyCoeff (ξ : PolyAlg p) {i.1}, by
    rw [TauCeti.mem_singleParityCheckCode, ← sum_powersetCard_one]
    simpa [show I.card - q = 1 by omega] using
      ((mem_solSpace_zero_iff (by omega) (ξ : PolyAlg p)).mp ξ.2).2⟩
  invFun c := ⟨∑ i : I, c.1 i • delta p i.1, by
    rw [mem_solSpace_zero_iff (by omega), show I.card - q = 1 by omega]
    refine ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_, ?_⟩
    · rw [← monomial_singleton, monomial_mem_polySubspace_iff]
      exact ⟨Finset.singleton_subset_iff.mpr i.2, Finset.card_singleton i.1⟩
    · rw [sum_powersetCard_one]; simp_rw [polyCoeff_sum_delta]
      exact (TauCeti.mem_singleParityCheckCode (ZMod 2) I).mp c.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ polyCoeff_add _ _ _)
  map_smul' r _ := Subtype.ext (funext fun _ ↦ polyCoeff_smul r _ _)
  left_inv ξ := Subtype.ext <| by
    have hmem : (ξ : PolyAlg p) ∈ polySubspace I 1 :=
      (show I.card - q = 1 by omega) ▸ solSpace_le_polySubspace p q 0 I ξ.2
    conv_rhs => rw [poly_eq_sum_powersetCard_of_mem_polySubspace hmem, sum_powersetCard_one]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [monomial_singleton]
  right_inv c := Subtype.ext (funext fun j ↦ polyCoeff_sum_delta I c.1 j)

/-- Pointwise evaluation of `solSpaceEquivSingleParityCheckCode`. -/
@[simp]
theorem solSpaceEquivSingleParityCheckCode_apply {p q : ℕ} {I : Finset (Fin p)}
    (hI : I.card = q + 1) (ξ : solSpace p q 0 I) (i : I) :
    (solSpaceEquivSingleParityCheckCode hI ξ).1 i = polyCoeff (ξ : PolyAlg p) {i.1} := (rfl)

/-- Pointwise evaluation of the inverse of `solSpaceEquivSingleParityCheckCode`. -/
@[simp]
theorem solSpaceEquivSingleParityCheckCode_symm_apply {p q : ℕ} {I : Finset (Fin p)}
    (hI : I.card = q + 1) (c : TauCeti.singleParityCheckCode (ZMod 2) I) :
    ((solSpaceEquivSingleParityCheckCode hI).symm c : PolyAlg p) =
      ∑ i : I, c.1 i • delta p i.1 := (rfl)

/-- On any minimal support `I` (`I.card = q + 1`), `finrank (ZMod 2) (solSpace p q 0 I) = q`. -/
theorem finrank_solSpace_zero {p q : ℕ} {I : Finset (Fin p)} (hI : I.card = q + 1) :
    Module.finrank (ZMod 2) (solSpace p q 0 I) = q := by
  rw [(solSpaceEquivSingleParityCheckCode hI).finrank_eq]
  have hcard := TauCeti.natCard_singleParityCheckCode (ZMod 2) I
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hcard
  have heq := Nat.pow_right_injective (by decide : 1 < 2) hcard
  rwa [Fintype.card_coe, hI, Nat.add_sub_cancel] at heq

private lemma card_sdiff_singleton_eq {p q : ℕ} {I : Finset (Fin p)} (hI : I.card = q + 1)
    {i₀ : Fin p} (hi₀ : i₀ ∈ I) : (I \ {i₀}).card = q := by
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hi₀, hI, Nat.add_sub_cancel]

/-- The `q` pivot polynomials `(fractonBranch hI hi₀ hj).poly = δ^{i₀} + δ^j` (`j ∈ I \ {i₀}`)
are linearly independent over `ZMod 2`. -/
theorem linearIndependent_fractonBranch_poly {p q : ℕ} {I : Finset (Fin p)}
    (hI : I.card = q + 1) {i₀ : Fin p} (hi₀ : i₀ ∈ I) :
    LinearIndependent (ZMod 2)
      (fun j : ↑(I \ {i₀}) ↦ (fractonBranch hI hi₀ (Finset.mem_sdiff.mp j.2).1).poly) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hk_ne : i₀ ≠ k.1 := fun heq ↦ (Finset.mem_sdiff.mp k.2).2 (Finset.mem_singleton.mpr heq.symm)
  have hcoeff := congrArg (fun ξ ↦ polyCoeff ξ {k.1}) hc
  rw [polyCoeff_zero, polyCoeff_sum, Finset.sum_eq_single k] at hcoeff
  · simpa [fractonBranch_poly, polyCoeff_smul, polyCoeff_delta_singleton, hk_ne] using hcoeff
  · intro j _ hjk
    simp [fractonBranch_poly, polyCoeff_smul, polyCoeff_delta_singleton, hk_ne,
      Subtype.coe_injective.ne hjk]
  · exact fun hm ↦ absurd (Finset.mem_univ k) hm

/-- Cardinality of `{ (fractonBranch hI hi₀ hj).poly | j ∈ I \ {i₀} }` equals `q`. -/
theorem ncard_fractonBranch_pivot_range {p q : ℕ} {I : Finset (Fin p)}
    (hI : I.card = q + 1) {i₀ : Fin p} (hi₀ : i₀ ∈ I) :
    (Set.range fun j : ↑(I \ {i₀}) ↦
      (fractonBranch hI hi₀ (Finset.mem_sdiff.mp j.2).1).poly).ncard = q := by
  rw [Set.ncard_range_of_injective (linearIndependent_fractonBranch_poly hI hi₀).injective,
    Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_sdiff_singleton_eq hI hi₀

/-- The `q` pivot polynomials `(fractonBranch hI hi₀ hj).poly = δ^{i₀} + δ^j` (`j ∈ I \ {i₀}`)
span `solSpace p q 0 I`. -/
theorem span_fractonBranch_poly_eq_solSpace {p q : ℕ} {I : Finset (Fin p)}
    (hI : I.card = q + 1) {i₀ : Fin p} (hi₀ : i₀ ∈ I) :
    Submodule.span (ZMod 2)
      (Set.range fun j : ↑(I \ {i₀}) ↦
        (fractonBranch hI hi₀ (Finset.mem_sdiff.mp j.2).1).poly) =
      solSpace p q 0 I := by
  have : Module.Finite (ZMod 2) (PolyAlg p) := Module.Finite.of_basis (polyBasis p)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩; exact fractonBranch_mem_solSpace hI hi₀ (Finset.mem_sdiff.mp j.2).1
  · rw [finrank_span_eq_card (linearIndependent_fractonBranch_poly hI hi₀), Fintype.card_coe,
      card_sdiff_singleton_eq hI hi₀, finrank_solSpace_zero hI]

/-! ### 3. Larger Support `t > q + 1`: Johnson Graph Reduction of `V_prim(I)` -/

private lemma sdiff_eq_singleton_of_inter_card {p d : ℕ} {s t : Finset (Fin p)}
    (hs : s.card = d) (hinter : (s ∩ t).card + 1 = d) :
    ∃ a ∈ s, a ∉ s ∩ t ∧ s = insert a (s ∩ t) := by
  have hdiff : (s \ (s ∩ t)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hs]; omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdiff
  rcases Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a) with ⟨has, haB⟩
  have hs_eq : s = insert a (s ∩ t) := by
    rw [← Finset.singleton_union, ← ha_eq, Finset.sdiff_union_of_subset Finset.inter_subset_left]
  exact ⟨a, has, haB, hs_eq⟩

private lemma monomial_add_monomial_mem_redSpace_of_card_inter {p q : ℕ} {I : Finset (Fin p)}
    (hI : q + 1 < I.card) {s t : Finset (Fin p)}
    (hs : s ∈ I.powersetCard (I.card - q)) (ht : t ∈ I.powersetCard (I.card - q))
    (hadj : (s ∩ t).card + 1 = I.card - q) :
    monomial s + monomial t ∈ redSpace p q 0 I := by
  rcases Finset.mem_powersetCard.mp hs with ⟨hsI, hscard⟩
  rcases Finset.mem_powersetCard.mp ht with ⟨htI, htcard⟩
  let B : Finset (Fin p) := s ∩ t
  have hBI : B ⊆ I := Finset.inter_subset_left.trans hsI
  have hBcard : B.card + 1 = I.card - q := hadj
  obtain ⟨a, has, haB, hs_eq⟩ := sdiff_eq_singleton_of_inter_card hscard hadj
  obtain ⟨b, hbt, hbB_ts, ht_eq⟩ :=
    sdiff_eq_singleton_of_inter_card htcard (by rwa [Finset.inter_comm] at hadj)
  have hbB : b ∉ B := fun h ↦ hbB_ts (Finset.inter_comm s t ▸ h)
  have hJI : I \ B ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
    obtain ⟨x, hxB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact (Finset.mem_sdiff.mp (heq.symm ▸ hBI hxB)).2 hxB⟩
  have hJcard : (I \ B).card = q + 1 := by rw [Finset.card_sdiff_of_subset hBI]; omega
  have hmem_red : embedMap (I \ B) I (delta p a + delta p b) ∈ redSpace p q 0 I := by
    rw [redSpace_def]
    exact Submodule.mem_iSup_of_mem ⟨I \ B, hJI, by omega⟩
      ⟨_, fractonBranch_mem_solSpace hJcard (Finset.mem_sdiff.mpr ⟨hsI has, haB⟩)
        (Finset.mem_sdiff.mpr ⟨htI hbt, hbB⟩), rfl⟩
  rwa [show embedMap (I \ B) I (delta p a + delta p b) = monomial s + monomial t by
    rw [embedMap_apply, Finset.sdiff_sdiff_eq_self hBI, add_mul, delta_mul_monomial_of_notMem haB,
      delta_mul_monomial_of_notMem hbB, ← hs_eq, ← show t = insert b B by
        rwa [Finset.inter_comm] at ht_eq]] at hmem_red

/-- Adjacent vertices in `SimpleGraph.johnsonGraph (↑I) (I.card - q)` yield
`monomial s + monomial t ∈ redSpace p q 0 I` for `q + 1 < I.card`. -/
theorem monomial_add_monomial_mem_redSpace_of_adj {p q : ℕ} {I : Finset (Fin p)}
    (hI : q + 1 < I.card) {u v : {u : Finset ↑I // u.card = I.card - q}}
    (hadj : (johnsonGraph (↑I) (I.card - q)).Adj u v) :
    monomial (u.1.map (Function.Embedding.subtype _)) +
      monomial (v.1.map (Function.Embedding.subtype _)) ∈ redSpace p q 0 I := by
  let emb : ↑I ↪ Fin p := Function.Embedding.subtype _
  have hmem : ∀ w : {u : Finset ↑I // u.card = I.card - q},
      w.1.map emb ∈ I.powersetCard (I.card - q) := fun w ↦ Finset.mem_powersetCard.mpr
    ⟨fun x hx ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2, by simp [w.2]⟩
  exact monomial_add_monomial_mem_redSpace_of_card_inter hI (hmem u) (hmem v) (by
    rw [← Finset.map_inter, Finset.card_map]; exact (johnsonGraph_adj (I.card - q) u v).mp hadj)

private lemma map_subtype_of_subset {p : ℕ} {I s : Finset (Fin p)} (hsI : s ⊆ I) :
    (s.subtype (· ∈ I)).map (Function.Embedding.subtype _) = s := by
  ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
    Subtype.exists]
  exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hsI hx, hx, rfl⟩⟩

/-- **Johnson-graph connectivity reduction**: for `q + 1 < I.card` and any two
`(I.card - q)`-subsets `s, t ⊆ I`, `monomial s + monomial t ∈ redSpace p q 0 I`. -/
theorem monomial_add_monomial_mem_redSpace {p q : ℕ} {I : Finset (Fin p)}
    (hI : q + 1 < I.card) {s t : Finset (Fin p)}
    (hs : s ∈ I.powersetCard (I.card - q)) (ht : t ∈ I.powersetCard (I.card - q)) :
    monomial s + monomial t ∈ redSpace p q 0 I := by
  rcases Finset.mem_powersetCard.mp hs with ⟨hsI, hscard⟩
  rcases Finset.mem_powersetCard.mp ht with ⟨htI, htcard⟩
  let emb : ↑I ↪ Fin p := Function.Embedding.subtype _
  obtain ⟨w⟩ := preconnected_johnsonGraph (↑I) (I.card - q)
    ⟨s.subtype (· ∈ I), by rw [← Finset.card_map emb, map_subtype_of_subset hsI, hscard]⟩
    ⟨t.subtype (· ∈ I), by rw [← Finset.card_map emb, map_subtype_of_subset htI, htcard]⟩
  have hwalk : ∀ {a b : {u : Finset ↑I // u.card = I.card - q}},
      (johnsonGraph (↑I) (I.card - q)).Walk a b →
      monomial (a.1.map emb) + monomial (b.1.map emb) ∈ redSpace p q 0 I := by
    intro a b w'; induction w' with
    | @nil x => rw [zmod2_add_self_poly]; exact (redSpace p q 0 I).zero_mem
    | @cons x y z hadj _ ih =>
      rw [← zmod2_add_cancel_poly (monomial (x.1.map emb)) (monomial (y.1.map emb))
        (monomial (z.1.map emb))]
      exact (redSpace p q 0 I).add_mem (monomial_add_monomial_mem_redSpace_of_adj hI hadj) ih
  have hw := hwalk w; rwa [map_subtype_of_subset hsI, map_subtype_of_subset htI] at hw

private lemma card_polySupp_zmod_eq_sum_polyCoeff {p d : ℕ} {I : Finset (Fin p)}
    {ξ : PolyAlg p} (hξ : ξ ∈ polySubspace I d) :
    ((polySupp ξ).card : ZMod 2) = ∑ T ∈ I.powersetCard d, polyCoeff ξ T := by
  obtain ⟨hsupp, hgrad⟩ := (mem_polySubspace_iff I d ξ).mp hξ
  have hsupp_sub : polySupp ξ ⊆ I.powersetCard d := fun T hT ↦ Finset.mem_powersetCard.mpr
    ⟨(mem_supportSubalg_iff I ξ).mp hsupp T hT, (mem_polyGrade_iff d ξ).mp hgrad T hT⟩
  rw [← Finset.sum_subset hsupp_sub (fun T _ hT ↦ not_not.mp ((mem_polySupp_iff ξ T).not.mp hT)),
    Finset.sum_congr rfl fun T hT ↦ (mem_polySupp_iff_eq_one ξ T).mp hT, Finset.sum_const,
    nsmul_eq_mul, mul_one]

private lemma polySupp_add_pair {p : ℕ} {ξ : PolyAlg p} {s t : Finset (Fin p)}
    (hs : s ∈ polySupp ξ) (ht : t ∈ polySupp ξ) (hst : t ≠ s) :
    polySupp (ξ + (monomial s + monomial t)) = (polySupp ξ \ {s, t}) := by
  classical
  ext u
  rw [mem_polySupp_iff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    polyCoeff_add, polyCoeff_add, polyCoeff_monomial, polyCoeff_monomial]
  by_cases hus : u = s
  · subst hus
    rw [(mem_polySupp_iff_eq_one ξ u).mp hs, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hst]
    exact ⟨fun h ↦ absurd (by decide : (1 + (1 + 0) : ZMod 2) = 0) h,
      fun h ↦ absurd (Or.inl rfl) h.2⟩
  · by_cases hut : u = t
    · subst hut
      rw [(mem_polySupp_iff_eq_one ξ u).mp ht, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hus,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact ⟨fun h ↦ absurd (by decide : (1 + (0 + 1) : ZMod 2) = 0) h,
        fun h ↦ absurd (Or.inr rfl) h.2⟩
    · simp [Ne.symm hus, Ne.symm hut, mem_polySupp_iff, hus, hut]

/-- **Johnson-graph vanishing of primitive generators**: `solSpace p q 0 I = redSpace p q 0 I`
whenever `q + 1 < I.card`. -/
theorem solSpace_eq_redSpace_of_add_one_lt {p q : ℕ} {I : Finset (Fin p)}
    (hI : q + 1 < I.card) : solSpace p q 0 I = redSpace p q 0 I := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (redSpace_le_solSpace p q 0 I)
  suffices hrec : ∀ n : ℕ, ∀ η ∈ solSpace p q 0 I,
      (polySupp η).card = n → η ∈ redSpace p q 0 I from hrec _ ξ hξ rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro η hη hcard; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [poly_eq_sum_polySupp η, Finset.card_eq_zero.mp hcard, Finset.sum_empty]
      exact (redSpace p q 0 I).zero_mem
    · obtain ⟨hsub, hsum⟩ := (mem_solSpace_zero_iff (by omega) η).mp hη
      obtain ⟨hsupp, hgrad⟩ := (mem_polySubspace_iff I (I.card - q) η).mp hsub
      have heven : ((polySupp η).card : ZMod 2) = 0 :=
        (card_polySupp_zmod_eq_sum_polyCoeff hsub).trans hsum
      have hne1 : n ≠ 1 := fun h1 ↦ absurd (by rwa [hcard, h1] at heven) (by decide)
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (polySupp η).card)
      obtain ⟨t, ht_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hs]; omega : 0 < ((polySupp η).erase s).card)
      rcases Finset.mem_erase.mp ht_er with ⟨hts, ht⟩
      have hpair_red : monomial s + monomial t ∈ redSpace p q 0 I :=
        monomial_add_monomial_mem_redSpace hI
          (Finset.mem_powersetCard.mpr
            ⟨(mem_supportSubalg_iff I η).mp hsupp s hs, (mem_polyGrade_iff _ η).mp hgrad s hs⟩)
          (Finset.mem_powersetCard.mpr
            ⟨(mem_supportSubalg_iff I η).mp hsupp t ht, (mem_polyGrade_iff _ η).mp hgrad t ht⟩)
      have hcard' : (polySupp (η + (monomial s + monomial t))).card < n := by
        rw [polySupp_add_pair hs ht hts, Finset.card_sdiff_of_subset
          (Finset.insert_subset_iff.mpr ⟨hs, Finset.singleton_subset_iff.mpr ht⟩),
          Finset.card_pair hts.symm]; omega
      have hη'_sol := (solSpace p q 0 I).add_mem hη (redSpace_le_solSpace p q 0 I hpair_red)
      rw [← show (η + (monomial s + monomial t)) + (monomial s + monomial t) = η by
        rw [add_assoc, zmod2_add_self_poly, add_zero]]
      exact (redSpace p q 0 I).add_mem (ih _ hcard' _ hη'_sol rfl) hpair_red

/-- Every larger support `I` (`q + 1 < I.card`) has trivial primitive quotient `V_prim(I) = 0`. -/
theorem subsingleton_primSpace_of_add_one_lt {p q : ℕ} {I : Finset (Fin p)}
    (hI : q + 1 < I.card) : Subsingleton (primSpace p q 0 I) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  intro ξ _; change (ξ : PolyAlg p) ∈ redSpace p q 0 I
  rw [← solSpace_eq_redSpace_of_add_one_lt hI]; exact ξ.2

/-! ### 4. Canonical `(p, q, 0)` QBP Fork Complex and Completeness -/

/-- Canonical pivot index `min' I` for a `(q + 1)`-element support `I : Finset (Fin p)`. -/
def fractonPivot {p q : ℕ} {I : Finset (Fin p)} (hI : I.card = q + 1) : Fin p :=
  I.min' (Finset.card_pos.mp (hI ▸ Nat.succ_pos q))

/-- `fractonPivot hI` belongs to `I`. -/
theorem fractonPivot_mem {p q : ℕ} {I : Finset (Fin p)} (hI : I.card = q + 1) :
    fractonPivot hI ∈ I := Finset.min'_mem I _

/-- Canonical index type of minimal `(p, q, 0)` pivot branches `(I, fractonPivot hI, j)`. -/
abbrev FractonBranchIdx (p q : ℕ) : Type :=
  Σ I : {I : Finset (Fin p) // I.card = q + 1}, ↑(I.1 \ {fractonPivot I.2})

/-- Cardinality of `FractonBranchIdx p q` is `Nat.choose p (q + 1) * q`. -/
theorem card_fractonBranchIdx (p q : ℕ) :
    Fintype.card (FractonBranchIdx p q) = Nat.choose p (q + 1) * q := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_coe, fun I : {I : Finset (Fin p) // I.card = q + 1} ↦
    card_sdiff_singleton_eq I.2 (fractonPivot_mem I.2), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_finset_len, Fintype.card_fin]

/-- Canonical family of `Nat.choose p (q + 1) * q` minimal `(p, q, 0)` bootstrap branches. -/
noncomputable def fractonBranches (p q : ℕ) : FractonBranchIdx p q → BootstrapBranch p q 0
  | ⟨I, j⟩ => fractonBranch I.2 (fractonPivot_mem I.2) (Finset.mem_sdiff.mp j.2).1

/-- Support of `fractonBranches p q l` is `l.1.1`. -/
@[simp, grind =]
theorem fractonBranches_support (p q : ℕ) (l : FractonBranchIdx p q) :
    (fractonBranches p q l).support = l.1.1 := (rfl)

/-- Polynomial of `fractonBranches p q l` is `delta p (fractonPivot l.1.2) + delta p l.2.1`. -/
@[simp, grind =]
theorem fractonBranches_poly (p q : ℕ) (l : FractonBranchIdx p q) :
    (fractonBranches p q l).poly = delta p (fractonPivot l.1.2) + delta p l.2.1 := (rfl)

/-- Canonical `(p, q, 0)` QBP fork complex built from `fractonBranches p q`. -/
noncomputable def fractonQBPComplex {p q : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    ForkComplex (fun l ↦ SectorBasisIdx Bit Check (fractonBranches p q l).support)
      (TPBasisIdx Bit Check q) (TPBasisIdx Bit Check 0) where
  d2 l := (tpChainGroupBasis (Bit := Bit) (Check := Check) q).equivFun.toLinearMap.comp
    (((fractonBranches p q l).branchMap C).comp (sectorBasis (Bit := Bit) (Check := Check)
      (fractonBranches p q l).support).equivFun.symm.toLinearMap)
  d1 := (tpChainGroupBasis (Bit := Bit) (Check := Check) 0).equivFun.toLinearMap.comp
    ((qbpBoundary1 C q 0 (Nat.zero_le q)).comp
      (tpChainGroupBasis (Bit := Bit) (Check := Check) q).equivFun.symm.toLinearMap)
  branch_cond l := LinearMap.ext fun z ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply]
    have hcomp := LinearMap.congr_fun (qbpBoundary1_comp_branchMap C (Nat.zero_le q)
      (fractonBranches p q l)) ((sectorBasis (Bit := Bit) (Check := Check)
        (fractonBranches p q l).support).equivFun.symm z)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp; rw [hcomp, LinearEquiv.map_zero]

/-- Branch boundary map `d2 l` of `fractonQBPComplex`. -/
theorem fractonQBPComplex_d2 {p q : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (l : FractonBranchIdx p q) :
    (fractonQBPComplex (q := q) C).d2 l =
      (tpChainGroupBasis (Bit := Bit) (Check := Check) q).equivFun.toLinearMap.comp
        (((fractonBranches p q l).branchMap C).comp (sectorBasis (Bit := Bit) (Check := Check)
          (fractonBranches p q l).support).equivFun.symm.toLinearMap) := (rfl)

/-- First boundary map `d1` of `fractonQBPComplex`. -/
theorem fractonQBPComplex_d1 {p q : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    (fractonQBPComplex (q := q) C).d1 =
      (tpChainGroupBasis (Bit := Bit) (Check := Check) 0).equivFun.toLinearMap.comp
        ((qbpBoundary1 C q 0 (Nat.zero_le q)).comp
          (tpChainGroupBasis (Bit := Bit) (Check := Check) q).equivFun.symm.toLinearMap) := (rfl)

private noncomputable def fractonPrim (p q : ℕ) (J : Finset (Fin p)) :
    Submodule (ZMod 2) (PolyAlg p) := if J.card = q + 1 then solSpace p q 0 J else ⊥

private lemma fractonPrim_compl (p q : ℕ) (J : Finset (Fin p)) (hJ : q < J.card) :
    solSpace p q 0 J = redSpace p q 0 J ⊔ fractonPrim p q J := by
  dsimp only [fractonPrim]; split_ifs with hcard
  · exact (sup_of_le_right (redSpace_le_solSpace p q 0 J)).symm
  · rw [sup_bot_eq]; exact solSpace_eq_redSpace_of_add_one_lt (by omega)

/-- Every solution `ξ ∈ solSpace p q 0 I` (`q < I.card`) has branch image contained in the
supremum of the minimal pivot branch images of `fractonBranches p q`. -/
theorem solSpace_branch_range_le_fractonQBPComplex {p q : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {I : Finset (Fin p)} (hI : q < I.card) {ξ : PolyAlg p} (hξ : ξ ∈ solSpace p q 0 I) :
    LinearMap.range ((branchOfSol hI hξ).branchMap C) ≤
      ⨆ l : FractonBranchIdx p q, LinearMap.range ((fractonBranches p q l).branchMap C) := by
  refine le_trans (solSpace_image_le_primitive C (fractonPrim p q) (fractonPrim_compl p q) hI hξ)
    (iSup₂_le fun b _ ↦ iSup_le fun hbP ↦ ?_)
  dsimp only [fractonPrim] at hbP; split_ifs at hbP with hcard
  · rw [← span_fractonBranch_poly_eq_solSpace hcard (fractonPivot_mem hcard)] at hbP
    refine qbp_branch_redundant_same_support C (fractonBranches p q) b (Submodule.span_mono ?_ hbP)
    rintro _ ⟨j, rfl⟩; exact ⟨⟨⟨b.support, hcard⟩, j⟩, rfl, rfl⟩
  · rw [Submodule.mem_bot] at hbP; rintro _ ⟨v, rfl⟩
    exact (Subtype.ext (by simp [hbP]) : b.branchMap C v = 0) ▸ Submodule.zero_mem _

/-- Supremum of `fractonBranches p q` branch images equals the supremum over all
`I` (`q < I.card`) and `ξ ∈ solSpace p q 0 I`. -/
theorem fractonQBPComplex_branch_iSup_eq_iSup_solSpace {p q : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    (⨆ l : FractonBranchIdx p q, LinearMap.range ((fractonBranches p q l).branchMap C)) =
      ⨆ (I : Finset (Fin p)) (hI : q < I.card) (ξ : solSpace p q 0 I),
        LinearMap.range ((branchOfSol hI ξ.2).branchMap C) := by
  refine le_antisymm (iSup_le fun l ↦ ?_) (iSup_le fun I ↦ iSup_le fun hI ↦ iSup_le fun ξ ↦
    solSpace_branch_range_le_fractonQBPComplex C hI ξ.2)
  have hI : q < (fractonBranches p q l).support.card := (fractonBranches p q l).support_card_gt
  have hsol : (fractonBranches p q l).poly ∈ solSpace p q 0 (fractonBranches p q l).support :=
    (mem_solSpace_iff_isBootstrapSolution hI _).mpr (fractonBranches p q l).isBootstrapSolution
  rw [← BootstrapBranch.ext (branchOfSol_support hI hsol) (branchOfSol_poly hI hsol)]
  exact le_iSup_of_le _ (le_iSup_of_le hI (le_iSup_of_le ⟨_, hsol⟩ le_rfl))

/-- `Z`-stabilizer code of `(fractonQBPComplex C).toCSSCode` equals the `equivFun` image of the
supremum of all minimal pivot branch images. -/
theorem zStabilizerCode_fractonQBPComplex_eq_map {p q : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    [∀ i, DecidableEq (Bit i)] [∀ i, DecidableEq (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    (fractonQBPComplex (q := q) C).toCSSCode.zStabilizerCode =
      (⨆ l : FractonBranchIdx p q, LinearMap.range ((fractonBranches p q l).branchMap C)).map
        (tpChainGroupBasis (Bit := Bit) (Check := Check) q).equivFun.toLinearMap := by
  rw [ForkComplex.toCSSCode_zStabilizerCode, Submodule.map_iSup]
  refine iSup_congr fun l ↦ SetLike.ext fun x ↦ ?_
  simp only [fractonQBPComplex_d2, LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨_, ⟨_, rfl⟩, hz⟩, fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦
    ⟨(sectorBasis (Bit := Bit) (Check := Check) (fractonBranches p q l).support).equivFun v,
      by simpa using hv⟩⟩

/-- **Stabilizer completeness (individual)**: for `q < I.card` and `ξ ∈ solSpace p q 0 I`,
`(fractonQBPComplex C).toCSSCode.zStabilizerCode` contains `(branchOfSol hI hξ).branchMap C`. -/
theorem solSpace_image_le_zStabilizerCode_fractonQBPComplex {p q : ℕ}
    {Bit Check : Fin p → Type*} [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    [∀ i, DecidableEq (Bit i)] [∀ i, DecidableEq (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {I : Finset (Fin p)} (hI : q < I.card) {ξ : PolyAlg p} (hξ : ξ ∈ solSpace p q 0 I) :
    (LinearMap.range ((branchOfSol hI hξ).branchMap C)).map
        (tpChainGroupBasis (Bit := Bit) (Check := Check) q).equivFun.toLinearMap ≤
      (fractonQBPComplex (q := q) C).toCSSCode.zStabilizerCode :=
  zStabilizerCode_fractonQBPComplex_eq_map C ▸
    Submodule.map_mono (solSpace_branch_range_le_fractonQBPComplex C hI hξ)

/-- **Stabilizer completeness (supremum)**: `(fractonQBPComplex C).toCSSCode.zStabilizerCode`
equals the supremum of all solution images over `q < I.card` and `ξ ∈ solSpace p q 0 I`. -/
theorem zStabilizerCode_fractonQBPComplex_eq_iSup_solSpace {p q : ℕ}
    {Bit Check : Fin p → Type*} [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    [∀ i, DecidableEq (Bit i)] [∀ i, DecidableEq (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    (fractonQBPComplex (q := q) C).toCSSCode.zStabilizerCode =
      ⨆ (I : Finset (Fin p)) (hI : q < I.card) (ξ : solSpace p q 0 I),
        (LinearMap.range ((branchOfSol hI ξ.2).branchMap C)).map
          (tpChainGroupBasis (Bit := Bit) (Check := Check) q).equivFun.toLinearMap := by
  rw [zStabilizerCode_fractonQBPComplex_eq_map,
    fractonQBPComplex_branch_iSup_eq_iSup_solSpace, Submodule.map_iSup]
  exact iSup_congr fun _ ↦ (Submodule.map_iSup _ _).trans
    (iSup_congr fun _ ↦ Submodule.map_iSup _ _)

/-- For every choice of classical input codes `C`, `(fractonQBPComplex C).toCSSCode` commutes. -/
theorem fractonQBPComplex_commutes {p q : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    [∀ i, DecidableEq (Bit i)] [∀ i, DecidableEq (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    (fractonQBPComplex (q := q) C).toCSSCode.Commutes :=
  (fractonQBPComplex (q := q) C).toCSSCode_commutes

/-! ### 5. Non-Vacuity Witnesses for `(3, 2, 0)` and `(4, 2, 0)` -/

/-- `(3, 2, 0)` X-cube support `Finset.univ` has `2` independent solutions and `2` branches. -/
theorem xcube_solSpace_finrank_and_branches :
    Module.finrank (ZMod 2) (solSpace 3 2 0 (Finset.univ : Finset (Fin 3))) = 2 ∧
      Fintype.card (FractonBranchIdx 3 2) = 2 :=
  ⟨finrank_solSpace_zero (by decide), by rw [card_fractonBranchIdx]; decide⟩

/-- `(4, 2, 0)` larger support `Finset.univ` has `V_prim = 0` and `8` pivot branches. -/
theorem fracton420_primSpace_subsingleton_and_branches :
    Subsingleton (primSpace 4 2 0 (Finset.univ : Finset (Fin 4))) ∧
      Fintype.card (FractonBranchIdx 4 2) = 8 :=
  ⟨subsingleton_primSpace_of_add_one_lt (by decide), by rw [card_fractonBranchIdx]; decide⟩

/-- Concrete commuting `(3, 2, 0)` QBP CSS code built from three `rep1DCode 3` repetition codes. -/
theorem fractonQBPComplex_rep1D_commutes :
    (fractonQBPComplex (q := 2) (fun _ : Fin 3 ↦ rep1DCode 3)).toCSSCode.Commutes :=
  fractonQBPComplex_commutes _

end Papers.arxiv_2601_22363
