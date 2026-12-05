module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2607_16890.Preliminaries

/-!
# Nearest Neighbour Decoding Criteria and $(\mathcal{G}, \eta)$-Evasive Subspaces

Formalizes the nearest-neighbour decoding criteria (`Preliminaries.tex:61-64`,
`ProbabiltyAnalysis.tex:5-23`) and $(\mathcal{G}, \eta)$-evasive subspace dimension bounds
(Section 6, `ProbabiltyAnalysis.tex:31-56`, Theorem 1) from Ermes Franch, Chunlei Li, and
Angelica Piccirillo, *"Decoding Desarguesian spread codes beyond half minimum distance"*
(`arXiv:2607.16890v1`).

## Main declarations

* **NND criteria (`Preliminaries.tex:61-64`, `ProbabiltyAnalysis.tex:5-23`)**:
  `subspaceDist_sup_scaledSubspace_toSubmodule`, `subspaceDist_le_iff_finrank_inf_ge`,
  `subspaceDist_lt_iff_finrank_inf_lt`, `isUniqueNearestNeighbourDecoded_sup_iff`,
  `isUniqueNearestNeighbourDecoded_sup_of_finrank_inf_le`,
  `isNearestNeighbourDecoded_sup_of_even_of_disjoint`.
* **Evasiveness & bounds (`ProbabiltyAnalysis.tex:31-56`, Theorem 1)**: `IsEvasive`,
  `IsDesarguesianEvasive`, `mul_finrank_le_of_forall_finrank_inf_span_le`,
  `IsDesarguesianEvasive.{mul_finrank_le,finrank_le_div,cast_finrank_le}`,
  `isDesarguesianEvasive_top_and_gt_div_of_eq_finrank`,
  `exists_counterexample_theorem_one_eta_eq_k`.

## Formalization Notes

* `ProbabiltyAnalysis.tex:50-56` states $1 \le \eta \le k$ instead of $1 \le \eta < k$; at
  $\eta = k$, $\mathbb{F}_{q^n}$ is $(\boldsymbol{\mathcal{D}}, k)$-evasive of dimension $k r >
  k^2 r / (k + 1)$ (`exists_counterexample_theorem_one_eta_eq_k`).
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Nearest Neighbour Decoder failure and unique-success criteria -/

section NearestNeighbourCriteria

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Subspace distance from $\mathcal{U} \sqcup \mathcal{B}$ to $b K$ ($b \neq 0$) when
$\mathcal{U} \le a K$ has dimension $k - d$ and $\mathcal{B}$ of dimension $t$ is disjoint from
$a K$. -/
theorem subspaceDist_sup_scaledSubspace_toSubmodule {K : IntermediateField F E} {a b : E}
    (hb : b ≠ 0) {U B : Submodule F E} {d t : ℕ} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) (hd : d ≤ Module.finrank F K)
    (hdimU : Module.finrank F U = Module.finrank F K - d) (hdimB : Module.finrank F B = t) :
    subspaceDist (U ⊔ B) (scaledSubspace F b K.toSubmodule) = 2 * Module.finrank F K - d + t -
      2 * Module.finrank F ↥((U ⊔ B) ⊓ scaledSubspace F b K.toSubmodule) := by
  rw [subspaceDist_eq_add_sub_two_mul, finrank_sup_eq_add_of_le_of_disjoint hU hdisj,
    finrank_scaledSubspace_toSubmodule hb, hdimU, hdimB]; omega

/-- Decoder failure criterion: $d_S(\mathcal{U} \sqcup \mathcal{B}, b K) \le d_S(\mathcal{U} \sqcup
\mathcal{B}, a K)$ iff $\dim_F((\mathcal{U} \sqcup \mathcal{B}) \cap b K) \ge k - d$. -/
theorem subspaceDist_le_iff_finrank_inf_ge {K : IntermediateField F E} {a b : E} (ha : a ≠ 0)
    (hb : b ≠ 0) {U B : Submodule F E} {d t : ℕ} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) (hd : d ≤ Module.finrank F K)
    (hdimU : Module.finrank F U = Module.finrank F K - d) (hdimB : Module.finrank F B = t) :
    subspaceDist (U ⊔ B) (scaledSubspace F b K.toSubmodule) ≤
        subspaceDist (U ⊔ B) (scaledSubspace F a K.toSubmodule) ↔
      Module.finrank F K - d ≤
        Module.finrank F ↥((U ⊔ B) ⊓ scaledSubspace F b K.toSubmodule) := by
  have hdist_b := subspaceDist_sup_scaledSubspace_toSubmodule hb hU hdisj hd hdimU hdimB
  have hdist_a : subspaceDist (U ⊔ B) (scaledSubspace F a K.toSubmodule) = d + t :=
    subspaceDist_comm _ (U ⊔ B) ▸ subspaceDist_sup_eq_add_of_disjoint
      (finrank_scaledSubspace_toSubmodule ha) hU hdisj hd hdimU hdimB
  have hinf_le : Module.finrank F ↥((U ⊔ B) ⊓ scaledSubspace F b K.toSubmodule) ≤
      Module.finrank F K :=
    (Submodule.finrank_mono inf_le_right).trans_eq (finrank_scaledSubspace_toSubmodule hb)
  omega

/-- Strict distance comparison $d_S(\mathcal{U} \sqcup \mathcal{B}, a K) < d_S(\mathcal{U} \sqcup
\mathcal{B}, b K)$ holds iff $\dim_F((\mathcal{U} \sqcup \mathcal{B}) \cap b K) < k - d$. -/
theorem subspaceDist_lt_iff_finrank_inf_lt {K : IntermediateField F E} {a b : E} (ha : a ≠ 0)
    (hb : b ≠ 0) {U B : Submodule F E} {d t : ℕ} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) (hd : d ≤ Module.finrank F K)
    (hdimU : Module.finrank F U = Module.finrank F K - d) (hdimB : Module.finrank F B = t) :
    subspaceDist (U ⊔ B) (scaledSubspace F a K.toSubmodule) <
        subspaceDist (U ⊔ B) (scaledSubspace F b K.toSubmodule) ↔
      Module.finrank F ↥((U ⊔ B) ⊓ scaledSubspace F b K.toSubmodule) <
        Module.finrank F K - d := by
  rw [← not_le, subspaceDist_le_iff_finrank_inf_ge ha hb hU hdisj hd hdimU hdimB, not_le]

/-- $a K$ is the unique nearest neighbour decoding of $\mathcal{U} \sqcup \mathcal{B}$ iff
$\dim_F((\mathcal{U} \sqcup \mathcal{B}) \cap b K) < k - d$ for all $b \in E^\times$ with
$b K \neq a K$. -/
theorem isUniqueNearestNeighbourDecoded_sup_iff {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U B : Submodule F E} {d t : ℕ} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) (hd : d ≤ Module.finrank F K)
    (hdimU : Module.finrank F U = Module.finrank F K - d) (hdimB : Module.finrank F B = t) :
    IsUniqueNearestNeighbourDecoded K (U ⊔ B) (scaledSubspace F a K.toSubmodule) ↔
      ∀ b : E, b ≠ 0 → scaledSubspace F b K.toSubmodule ≠ scaledSubspace F a K.toSubmodule →
        Module.finrank F ↥((U ⊔ B) ⊓ scaledSubspace F b K.toSubmodule) <
          Module.finrank F K - d := by
  rw [isUniqueNearestNeighbourDecoded_iff]
  refine ⟨fun ⟨_, h⟩ b hb hne ↦
      (subspaceDist_lt_iff_finrank_inf_lt ha hb hU hdisj hd hdimU hdimB).mp
        (h _ (scaledSubspace_toSubmodule_mem_desarguesianSpread K hb) hne),
    fun h ↦ ⟨scaledSubspace_toSubmodule_mem_desarguesianSpread K ha, fun C hC hne ↦ ?_⟩⟩
  rcases mem_desarguesianSpread_iff.mp hC with ⟨b, hb, rfl⟩
  exact (subspaceDist_lt_iff_finrank_inf_lt ha hb hU hdisj hd hdimU hdimB).mpr (h b hb hne)

/-- Sufficient $\eta$-bound for unique nearest neighbour decoding when $\eta < k - d$. -/
theorem isUniqueNearestNeighbourDecoded_sup_of_finrank_inf_le {K : IntermediateField F E} {a : E}
    (ha : a ≠ 0) {U B : Submodule F E} {d t η : ℕ} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) B) (hd : d ≤ Module.finrank F K)
    (hdimU : Module.finrank F U = Module.finrank F K - d) (hdimB : Module.finrank F B = t)
    (hη : η < Module.finrank F K - d)
    (hinf : ∀ b : E, b ≠ 0 → scaledSubspace F b K.toSubmodule ≠ scaledSubspace F a K.toSubmodule →
      Module.finrank F ↥((U ⊔ B) ⊓ scaledSubspace F b K.toSubmodule) ≤ η) :
    IsUniqueNearestNeighbourDecoded K (U ⊔ B) (scaledSubspace F a K.toSubmodule) :=
  (isUniqueNearestNeighbourDecoded_sup_iff ha hU hdisj hd hdimU hdimB).mpr
    fun b hb hne ↦ (hinf b hb hne).trans_lt hη

/-- When $\dim_F K = 2 s$ and $\mathcal{R} = \mathcal{U}_a \sqcup \mathcal{U}_b$ is formed by
$s$-dimensional subspaces $\mathcal{U}_a \le a K$ and $\mathcal{U}_b \le b K$ ($a K \neq b K$),
both $a K$ and $b K$ achieve the minimum subspace distance to $\mathcal{R}$ over the spread. -/
theorem isNearestNeighbourDecoded_sup_of_even_of_disjoint {K : IntermediateField F E} {s : ℕ}
    (hk : Module.finrank F K = 2 * s) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : scaledSubspace F a K.toSubmodule ≠ scaledSubspace F b K.toSubmodule)
    {Ua Ub : Submodule F E} (hUa : Ua ≤ scaledSubspace F a K.toSubmodule)
    (hUb : Ub ≤ scaledSubspace F b K.toSubmodule)
    (hdimUa : Module.finrank F Ua = s) (hdimUb : Module.finrank F Ub = s) :
    IsNearestNeighbourDecoded K (Ua ⊔ Ub) (scaledSubspace F a K.toSubmodule) ∧
      IsNearestNeighbourDecoded K (Ua ⊔ Ub) (scaledSubspace F b K.toSubmodule) := by
  obtain ⟨hdist_a, hdist_b, _⟩ :=
    subspaceDist_sup_eq_of_even_of_disjoint hk ha hb hne hUa hUb hdimUa hdimUb
  have hdimR : Module.finrank F ↥(Ua ⊔ Ub) = 2 * s := by
    rw [finrank_sup_eq_add_of_le_of_disjoint hUa
      (((disjoint_scaledSubspace_toSubmodule_iff ha hb).mpr hne).mono_right hUb), hdimUa, hdimUb]
    omega
  have hmin : ∀ C ∈ desarguesianSpread K, 2 * s ≤ subspaceDist (Ua ⊔ Ub) C := fun C hC ↦ by
    rcases mem_desarguesianSpread_iff.mp hC with ⟨c, hc, rfl⟩
    by_cases hcb : scaledSubspace F c K.toSubmodule = scaledSubspace F b K.toSubmodule
    · rw [hcb, hdist_b]
    · have hdisj_bc :=
        ((disjoint_scaledSubspace_toSubmodule_iff hb hc).mpr (Ne.symm hcb)).mono_left hUb
      have hgrass :=
        Submodule.finrank_sup_add_finrank_inf_eq ((Ua ⊔ Ub) ⊓ scaledSubspace F c K.toSubmodule) Ub
      have hsup_le : Module.finrank F ↥(((Ua ⊔ Ub) ⊓ scaledSubspace F c K.toSubmodule) ⊔ Ub) ≤
          2 * s := hdimR ▸ Submodule.finrank_mono (sup_le inf_le_left le_sup_right)
      rw [(hdisj_bc.symm.mono_left inf_le_right).eq_bot, finrank_bot, add_zero, hdimUb] at hgrass
      rw [subspaceDist_eq_add_sub_two_mul, hdimR, finrank_scaledSubspace_toSubmodule hc, hk]
      omega
  exact ⟨isNearestNeighbourDecoded_iff.mpr
      ⟨scaledSubspace_toSubmodule_mem_desarguesianSpread K ha, fun C hC ↦ hdist_a.symm ▸ hmin C hC⟩,
    isNearestNeighbourDecoded_iff.mpr
      ⟨scaledSubspace_toSubmodule_mem_desarguesianSpread K hb, fun C hC ↦ hdist_b.symm ▸ hmin C hC⟩⟩

end NearestNeighbourCriteria

/-! ### 2. $(\mathcal{G}, \eta)$-evasive subspaces and dimension bounds -/

section EvasiveSubspaces

variable {F V E : Type*} [Field F] [AddCommGroup V] [Module F V] [Field E] [Algebra F E]

/-- An $F$-subspace $W \le V$ is $(\mathcal{G}, \eta)$-evasive if $\dim_F(W \cap S) \le \eta$ for
all $S \in \mathcal{G}$. -/
def IsEvasive (G : Set (Submodule F V)) (η : ℕ) (W : Submodule F V) : Prop :=
  ∀ S ∈ G, Module.finrank F ↥(W ⊓ S) ≤ η

/-- Definitional expansion of `IsEvasive`. -/
lemma isEvasive_def (G : Set (Submodule F V)) (η : ℕ) (W : Submodule F V) :
    IsEvasive G η W ↔ ∀ S ∈ G, Module.finrank F ↥(W ⊓ S) ≤ η := by rfl

@[simp, grind =] lemma isEvasive_iff {G : Set (Submodule F V)} {η : ℕ} {W : Submodule F V} :
    IsEvasive G η W ↔ ∀ S ∈ G, Module.finrank F ↥(W ⊓ S) ≤ η := by rfl

/-- Evasiveness is monotone in the intersection bound $\eta$. -/
lemma IsEvasive.mono_eta {G : Set (Submodule F V)} {η₁ η₂ : ℕ} {W : Submodule F V}
    (h : IsEvasive G η₁ W) (hη : η₁ ≤ η₂) : IsEvasive G η₂ W := fun S hS ↦ (h S hS).trans hη

/-- Evasiveness is antitone in the target family $\mathcal{G}$. -/
lemma IsEvasive.mono_set {G₁ G₂ : Set (Submodule F V)} {η : ℕ} {W : Submodule F V}
    (h : IsEvasive G₂ η W) (hG : G₁ ⊆ G₂) : IsEvasive G₁ η W := fun S hS ↦ h S (hG hS)

/-- Evasiveness is inherited by subspaces $W_1 \le W_2$. -/
lemma IsEvasive.mono_subspace [FiniteDimensional F V] {G : Set (Submodule F V)} {η : ℕ}
    {W₁ W₂ : Submodule F V} (h : IsEvasive G η W₂) (hW : W₁ ≤ W₂) : IsEvasive G η W₁ :=
  fun S hS ↦ (Submodule.finrank_mono (inf_le_inf_right S hW)).trans (h S hS)

/-- An $F$-subspace $W \le E$ is $(\boldsymbol{\mathcal{D}}, \eta)$-evasive with respect to the
Desarguesian spread $\boldsymbol{\mathcal{D}} = \{b K \mid b \in E^\times\}$. -/
def IsDesarguesianEvasive (K : IntermediateField F E) (η : ℕ) (W : Submodule F E) : Prop :=
  IsEvasive (desarguesianSpread K) η W

/-- Definitional expansion of `IsDesarguesianEvasive`. -/
lemma isDesarguesianEvasive_def (K : IntermediateField F E) (η : ℕ) (W : Submodule F E) :
    IsDesarguesianEvasive K η W ↔ IsEvasive (desarguesianSpread K) η W := by rfl

@[simp, grind =] lemma isDesarguesianEvasive_iff {K : IntermediateField F E} {η : ℕ}
    {W : Submodule F E} :
    IsDesarguesianEvasive K η W ↔
      ∀ b : E, b ≠ 0 → Module.finrank F ↥(W ⊓ scaledSubspace F b K.toSubmodule) ≤ η := by
  rw [isDesarguesianEvasive_def, isEvasive_iff]
  refine ⟨fun h b hb ↦ h _ (scaledSubspace_toSubmodule_mem_desarguesianSpread K hb),
    fun h S hS ↦ ?_⟩
  rcases mem_desarguesianSpread_iff.mp hS with ⟨b, hb, rfl⟩; exact h b hb

/-- Desarguesian evasiveness is monotone in the intersection bound $\eta$. -/
lemma IsDesarguesianEvasive.mono_eta {K : IntermediateField F E} {η₁ η₂ : ℕ} {W : Submodule F E}
    (h : IsDesarguesianEvasive K η₁ W) (hη : η₁ ≤ η₂) : IsDesarguesianEvasive K η₂ W :=
  IsEvasive.mono_eta h hη

/-- Desarguesian evasiveness is inherited by subspaces $W_1 \le W_2$. -/
lemma IsDesarguesianEvasive.mono_subspace [FiniteDimensional F E] {K : IntermediateField F E}
    {η : ℕ} {W₁ W₂ : Submodule F E} (h : IsDesarguesianEvasive K η W₂) (hW : W₁ ≤ W₂) :
    IsDesarguesianEvasive K η W₁ := IsEvasive.mono_subspace h hW

private lemma sum_finrank_le_mul_finrank_add_finrank_iInf [FiniteDimensional F V] :
    ∀ (m : ℕ) (U : Fin (m + 1) → Submodule F V), ∑ i : Fin (m + 1), Module.finrank F (U i) ≤
      m * Module.finrank F V + Module.finrank F ↥(⨅ i : Fin (m + 1), U i)
  | 0, U => by
    have hinf : (⨅ i : Fin 1, U i) = U 0 :=
      le_antisymm (iInf_le U 0) (le_iInf fun i ↦ Subsingleton.elim i 0 ▸ le_rfl)
    rw [Fin.sum_univ_one, zero_mul, zero_add, hinf]
  | m + 1, U => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_finrank_le_mul_finrank_add_finrank_iInf m fun i ↦ U (Fin.castSucc i)
    let I : Submodule F V := ⨅ i : Fin (m + 1), U (Fin.castSucc i); let L := U (Fin.last (m + 1))
    have hiInf : (⨅ i : Fin (m + 2), U i) = I ⊓ L := le_antisymm
      (le_inf (le_iInf fun i ↦ iInf_le U (Fin.castSucc i)) (iInf_le U (Fin.last (m + 1))))
      (le_iInf (Fin.lastCases inf_le_right fun i ↦ inf_le_left.trans (iInf_le _ i)))
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq I L
    have hsup := Submodule.finrank_le (I ⊔ L)
    change ∑ x, Module.finrank F ↥(U (Fin.castSucc x)) + Module.finrank F L ≤
      (m + 1) * Module.finrank F V + Module.finrank F ↥(⨅ i, U i)
    change ∑ x, Module.finrank F ↥(U (Fin.castSucc x)) ≤
      m * Module.finrank F V + Module.finrank F I at ih
    rw [hiInf, Nat.succ_mul m (Module.finrank F V)]; omega

private noncomputable def ksmulLinearEquiv {K : Type*} [Field K] [Algebra F K] {M : Type*}
    [AddCommGroup M] [Module F M] [Module K M] [IsScalarTower F K M] {k : K} (hk : k ≠ 0) :
    M ≃ₗ[F] M where
  toFun m := k • m; invFun m := k⁻¹ • m; map_add' := smul_add k
  map_smul' c m := by
    rw [RingHom.id_apply, ← algebraMap_smul K c m, ← smul_assoc, smul_eq_mul, mul_comm, mul_smul,
      algebraMap_smul K c (k • m)]
  left_inv m := inv_smul_smul₀ hk m; right_inv m := smul_inv_smul₀ hk m

/-- Algebraic Bartoli–Csajbók–Marino–Polverino evasive bound over a scalar tower $F \subseteq K$
acting on $M$: if $\eta < \dim_F K$ and $\dim_F(W \cap K m) \le \eta$ for all $m \neq 0$, then
$(\eta + 1)\dim_F W \le \eta \dim_F M$. -/
theorem mul_finrank_le_of_forall_finrank_inf_span_le {K : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F K] {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    [Module K M] [IsScalarTower F K M] {η : ℕ} {W : Submodule F M} (hη : η < Module.finrank F K)
    (hev : ∀ m : M, m ≠ 0 →
      Module.finrank F ↥(W ⊓ (Submodule.span K ({m} : Set M)).restrictScalars F) ≤ η) :
    (η + 1) * Module.finrank F W ≤ η * Module.finrank F M := by
  obtain ⟨S, -, hdimS⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F K)
    (finrank_top F K ▸ Nat.succ_le_of_lt hη)
  let bS : Module.Basis (Fin (η + 1)) F S :=
    (Module.finBasis F S).reindex (Fintype.equivFinOfCardEq (by simp [hdimS]))
  have hbS_ne : ∀ i : Fin (η + 1), (bS i : K) ≠ 0 := fun i h0 ↦ bS.ne_zero i (Subtype.ext h0)
  let U : Fin (η + 1) → Submodule F M :=
    fun i ↦ W.map (ksmulLinearEquiv (F := F) (M := M) (inv_ne_zero (hbS_ne i))).toLinearMap
  have hdimU : ∀ i : Fin (η + 1), Module.finrank F (U i) = Module.finrank F W := fun i ↦
    (W.equivMapOfInjective _
      (ksmulLinearEquiv (F := F) (M := M) (inv_ne_zero (hbS_ne i))).injective).symm.finrank_eq
  have hbot : (⨅ i : Fin (η + 1), U i) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro m hm; by_contra hm0
    have hmemW : ∀ i : Fin (η + 1), (bS i : K) • m ∈ W := fun i ↦ by
      rcases Submodule.mem_map.mp ((Submodule.mem_iInf _).mp hm i) with ⟨w, hwW, hmw⟩
      exact (show (bS i : K) • m = w from
        (congrArg ((bS i : K) • ·) hmw).symm.trans (smul_inv_smul₀ (hbS_ne i) w)) ▸ hwW
    let φ : S →ₗ[F] M :=
      { toFun := fun s ↦ (s : K) • m, map_add' := fun s₁ s₂ ↦ add_smul (s₁ : K) (s₂ : K) m
        map_smul' := fun c s ↦ by
          change ((c • s : S) : K) • m = c • ((s : K) • m); rw [Submodule.coe_smul, smul_assoc] }
    have hφ_inj : Function.Injective φ :=
      (injective_iff_map_eq_zero φ).mpr fun s hs ↦
        Subtype.ext <| (smul_eq_zero.mp hs).resolve_right hm0
    have hrange_le :
        LinearMap.range φ ≤ W ⊓ (Submodule.span K ({m} : Set M)).restrictScalars F := by
      rintro _ ⟨s, rfl⟩; refine ⟨?_, Submodule.mem_span_singleton.mpr ⟨(s : K), rfl⟩⟩
      have hs_eq : (s : K) = ∑ i : Fin (η + 1), bS.repr s i • (bS i : K) := by
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using
          congrArg (S.subtype : S →ₗ[F] K) (bS.sum_repr s).symm
      change (s : K) • m ∈ W; rw [hs_eq, Finset.sum_smul]
      exact Submodule.sum_mem W fun i _ ↦
        smul_assoc (bS.repr s i) (bS i : K) m ▸ W.smul_mem (bS.repr s i) (hmemW i)
    have h := Submodule.finrank_mono hrange_le
    rw [LinearMap.finrank_range_of_inj hφ_inj, hdimS] at h; exact (hev m hm0).not_gt h
  have hineq := sum_finrank_le_mul_finrank_add_finrank_iInf η U
  simp only [hdimU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hineq
  rwa [hbot, finrank_bot, add_zero] at hineq

/-- Multiplicative dimension bound for $(\boldsymbol{\mathcal{D}}, \eta)$-evasive subspaces when
$\eta < \dim_F K$. -/
theorem IsDesarguesianEvasive.mul_finrank_le [FiniteDimensional F E] {K : IntermediateField F E}
    {η : ℕ} {W : Submodule F E} (hW : IsDesarguesianEvasive K η W) (hη : η < Module.finrank F K) :
    (η + 1) * Module.finrank F W ≤ η * Module.finrank F E := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  refine mul_finrank_le_of_forall_finrank_inf_span_le (K := K) hη fun b hb ↦ ?_
  rw [← scaledSubspace_toSubmodule_eq_span K b]; exact isDesarguesianEvasive_iff.mp hW b hb

/-- Floor-division dimension bound for $(\boldsymbol{\mathcal{D}}, \eta)$-evasive subspaces when
$\eta < \dim_F K$. -/
theorem IsDesarguesianEvasive.finrank_le_div [FiniteDimensional F E] {K : IntermediateField F E}
    {η : ℕ} {W : Submodule F E} (hW : IsDesarguesianEvasive K η W) (hη : η < Module.finrank F K) :
    Module.finrank F W ≤ (η * Module.finrank F E) / (η + 1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos η), mul_comm]; exact hW.mul_finrank_le hη

/-- Rational form of the Desarguesian evasive dimension bound: when $\dim_F E = \dim_F K \cdot r$
and $\eta < \dim_F K$, $\dim_F W \le \eta (\dim_F K) r / (\eta + 1)$ in $\mathbb{Q}$. -/
theorem IsDesarguesianEvasive.cast_finrank_le [FiniteDimensional F E] {K : IntermediateField F E}
    {η r : ℕ} {W : Submodule F E} (hW : IsDesarguesianEvasive K η W)
    (hn : Module.finrank F E = Module.finrank F K * r) (hη : η < Module.finrank F K) :
    (Module.finrank F W : ℚ) ≤ (η * Module.finrank F K * r : ℚ) / (η + 1) := by
  have hmul := hW.mul_finrank_le hη; rw [hn, ← mul_assoc] at hmul
  have hq : ((η : ℚ) + 1) * (Module.finrank F W : ℚ) ≤
      (η : ℚ) * (Module.finrank F K : ℚ) * r := by exact_mod_cast hmul
  exact (le_div_iff₀ (by positivity : (0 : ℚ) < (η : ℚ) + 1)).mpr (by linarith)

/-- At $\eta = \dim_F K$, $\top$ is $(\boldsymbol{\mathcal{D}}, \eta)$-evasive while $\dim_F \top >
(\eta \dim_F E) / (\eta + 1)$. -/
theorem isDesarguesianEvasive_top_and_gt_div_of_eq_finrank [FiniteDimensional F E]
    {K : IntermediateField F E} {η : ℕ} (hη : η = Module.finrank F K) :
    IsDesarguesianEvasive K η (⊤ : Submodule F E) ∧
      (η * Module.finrank F E) / (η + 1) < Module.finrank F (⊤ : Submodule F E) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  refine ⟨isDesarguesianEvasive_iff.mpr fun b hb ↦ ?_, ?_⟩
  · rw [top_inf_eq, finrank_scaledSubspace_toSubmodule hb, hη]
  · rw [finrank_top]
    exact Nat.div_lt_of_lt_mul ((Nat.lt_add_of_pos_right Module.finrank_pos).trans_eq
      (Nat.succ_mul η (Module.finrank F E)).symm)

/-- Concrete counterexample over $\mathbb{F}_2 \subset \mathbb{F}_4 \subset \mathbb{F}_{16}$ at
$\eta = k = 2$ ($r = 2$, $n = 4$): $\top$ is $(\boldsymbol{\mathcal{D}}, 2)$-evasive with
$\dim_{\mathbb{F}_2} \top = 4 > 2 \cdot 2 \cdot 2 / (2 + 1) = 8 / 3$. -/
theorem exists_counterexample_theorem_one_eta_eq_k :
    ∃ K : IntermediateField (ZMod 2) (GaloisField 2 4),
      Module.finrank (ZMod 2) K = 2 ∧
      Module.finrank (ZMod 2) (GaloisField 2 4) = Module.finrank (ZMod 2) K * 2 ∧
      IsDesarguesianEvasive K 2 (⊤ : Submodule (ZMod 2) (GaloisField 2 4)) ∧
      ((2 * 2 * 2 : ℚ) / (2 + 1)) <
        (Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 4)) : ℚ) := by
  have hfin2 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  have hfin4 : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 2)
    (L := GaloisField 2 4) (by rw [hfin2, hfin4]; exact ⟨2, rfl⟩)
  have hK : Module.finrank (ZMod 2) f.fieldRange = 2 :=
    f.equivFieldRange.symm.toLinearEquiv.finrank_eq.trans hfin2
  exact ⟨f.fieldRange, hK, by rw [hK, hfin4],
    (isDesarguesianEvasive_top_and_gt_div_of_eq_finrank (E := GaloisField 2 4) hK.symm).1,
    by rw [finrank_top, hfin4]; norm_num⟩

end EvasiveSubspaces

end Papers.arxiv_2607_16890
