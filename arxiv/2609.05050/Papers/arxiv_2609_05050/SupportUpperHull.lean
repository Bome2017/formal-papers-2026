module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-Pin Hsu, "Sarymsakov-Type Semigroups
   With Support Dominance and Nested Mixing Cores", arXiv:2609.05050,
   https://arxiv.org/abs/2609.05050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05050.Preliminaries

/-!
# Section III: A Power-Generated Support Upper Hull

Formalizes Section III (`A Power-Generated Support Upper Hull`) of `arXiv:2609.05050`:

* Principal support upper sets $\uparrow A$, support upper hulls
  $\uparrow \mathcal{G}$, the non-Sarymsakov power exponent set $K(R)$, the equal-pattern
  baseline class $\mathcal{E}(R)$, and the
  power-generated support upper hull $\mathcal{U}(R)$.
* Finiteness and initial-segment structure of $K(R)$ for SIA and `GE` generators
  $R \in \mathcal{S}_n$.
* **Theorem 1**: Finite
  representation $\mathcal{U}(R) = \mathcal{T}_0 \cup \bigcup_{k \in K(R)} \uparrow R^k$,
  semigroup closure of $\mathcal{U}(R)$, the SIA property of all members of $\mathcal{U}(R)$,
  consensus-set convergence on compact subsets $\mathcal{P} \subseteq \mathcal{U}(R)$, and the
  inclusion $\mathcal{E}(R) \subseteq \mathcal{U}(R)$.
* **Example 1**: Explicit $3 \times 3$ stochastic matrices
  $R$ and $P$ demonstrating $\mathcal{E}(R) \subsetneq \mathcal{U}(R)$ via
  $P \in \mathcal{U}(R) \setminus \mathcal{E}(R)$.
* **Remark 2 (`Interpretation of the support enlargement`)**: Nonnegative additive perturbations
  between row-stochastic matrices vanish ($P = Q + A$ with $P, Q \in \mathcal{S}_n$ and $A \ge 0$
  forces $A = 0$).
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2609_05050

/-! ### 1. Support Upper Hulls and Properties of $K(R)$ -/

/-- Support dominance becomes antisymmetric on supports: $A \succeq B$ and $B \succeq A$ if and
only if $\mathrm{supp}(A) = \mathrm{supp}(B)$ (Section III, p. 2, l. 200). -/
theorem supportDominates_antisymm_iff {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} :
    SupportDominates A B ∧ SupportDominates B A ↔ matrixSupport A = matrixSupport B :=
  ⟨fun ⟨hAB, hBA⟩ ↦ Set.Subset.antisymm hBA hAB,
   fun h ↦ ⟨by rw [supportDominates_def, h], by rw [supportDominates_def, h]⟩⟩

/-- Every matrix in the principal support upper set $\uparrow A$ is row-stochastic. -/
theorem principalSupportUpper_subset_rowStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    principalSupportUpper A ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  fun _ hP ↦ hP.1

/-- Every row-stochastic matrix belongs to its own principal support upper set. -/
theorem self_mem_principalSupportUpper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ rowStochastic ℝ (Fin n)) : A ∈ principalSupportUpper A :=
  ⟨hA, supportDominates_refl A⟩

/-- Every matrix in the support upper hull $\uparrow \mathcal{G}$ is row-stochastic. -/
theorem supportUpperHull_subset_rowStochastic {n : ℕ}
    (G : Set (Matrix (Fin n) (Fin n) ℝ)) :
    supportUpperHull G ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  rintro P hP
  rw [mem_supportUpperHull_iff] at hP
  obtain ⟨_, _, hPA⟩ := hP
  exact hPA.1

/-- Equivalence between the two forms of Equation (15):
$\mathcal{U}(R) = \mathcal{T}_0 \cup \uparrow \{R^k : k \ge 1\} =
\mathcal{T}_0 \cup \bigcup_{k \ge 1} \uparrow R^k$. -/
theorem powerSupportUpperHull_eq_union_supportUpperHull {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ) :
    powerSupportUpperHull R =
      SarymsakovClass n ∪ supportUpperHull {A | ∃ k : ℕ, 1 ≤ k ∧ R ^ k = A} := by
  ext P
  simp only [mem_powerSupportUpperHull_iff, Set.mem_union, mem_supportUpperHull_iff,
    Set.mem_ofPred]
  refine or_congr Iff.rfl ⟨fun ⟨k, hk, hP⟩ ↦ ⟨R ^ k, ⟨k, hk, rfl⟩, hP⟩, ?_⟩
  rintro ⟨_, ⟨k, hk, rfl⟩, hP⟩
  exact ⟨k, hk, hP⟩

/-- If $R$ is `GE` and $R^k$ is `GR`, then $R^{k + \ell} = R^k R^\ell$ is `GR` for every
$\ell \ge 1$ (Section III, p. 2, l. 217–218). -/
theorem isGR_pow_add_of_isGE {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hRGE : IsGE R) {k l : ℕ} (hk : IsGR (R ^ k)) (hl : 1 ≤ l) :
    IsGR (R ^ (k + l)) := by
  rw [pow_add]
  have hRl : IsGE (R ^ l) := hRGE.pow hl
  exact isGR_of_supportDominates_mul_left
    (isNonneg_mul hk.1.1 hRl.1.1) (supportDominates_refl _) hk hRl

/-- If $R \in \mathcal{S}_n$ is `GE` and $R^k \in \mathcal{T}_0$, then $R^{k + \ell} \in
\mathcal{T}_0$ for every $\ell \ge 1$ (Section III, p. 2, l. 217–218). -/
theorem pow_add_mem_sarymsakovClass_of_isGE {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ rowStochastic ℝ (Fin n)) (hRGE : IsGE R)
    {k l : ℕ} (hk : R ^ k ∈ SarymsakovClass n) (hl : 1 ≤ l) :
    R ^ (k + l) ∈ SarymsakovClass n :=
  ⟨Submonoid.pow_mem _ hR (k + l), isGR_pow_add_of_isGE hRGE hk.2 hl⟩

/-- For an SIA and `GE` matrix $R \in \mathcal{S}_n$, all sufficiently large powers $R^k$ belong to
the Sarymsakov class $\mathcal{T}_0$ (Section III, p. 2, l. 217–218). -/
theorem exists_pow_mem_sarymsakovClass_of_isSIA_of_isGE {n : ℕ} [NeZero n]
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ rowStochastic ℝ (Fin n))
    (hRSIA : IsSIA R) (hRGE : IsGE R) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → R ^ k ∈ SarymsakovClass n := by
  obtain ⟨k₀, hk₀, hScr⟩ := (isSIA_iff_exists_pow_isScrambling hR).mp hRSIA
  have hk₀_mem : R ^ k₀ ∈ SarymsakovClass n :=
    ⟨Submonoid.pow_mem _ hR k₀, isGR_of_isScrambling hScr⟩
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact hk₀_mem
  · have hdecomp : k = k₀ + (k - k₀) := (Nat.add_sub_of_le hk).symm
    rw [hdecomp]
    exact pow_add_mem_sarymsakovClass_of_isGE hR hRGE hk₀_mem (by omega)

/-- For an SIA and `GE` matrix $R \in \mathcal{S}_n$, the set $K(R)$ of non-Sarymsakov power
exponents is finite (Section III, p. 2, l. 217). -/
theorem finite_nonSarymsakovPowers {n : ℕ} [NeZero n]
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ rowStochastic ℝ (Fin n))
    (hRSIA : IsSIA R) (hRGE : IsGE R) :
    (nonSarymsakovPowers R).Finite := by
  obtain ⟨k₀, _, hk₀⟩ := exists_pow_mem_sarymsakovClass_of_isSIA_of_isGE hR hRSIA hRGE
  refine (Set.finite_Iio k₀).subset fun k hk ↦ ?_
  rw [Set.mem_Iio]
  by_contra hge
  exact hk.2 (hk₀ k (not_lt.mp hge))

/-- For a `GE` matrix $R \in \mathcal{S}_n$, $K(R)$ is downwardly closed in $\{k : 1 \le k\}$: if
$k \in K(R)$ and $1 \le j \le k$, then $j \in K(R)$ (Section III, p. 2, l. 217–218). -/
theorem nonSarymsakovPowers_downward_closed {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ rowStochastic ℝ (Fin n))
    (hRGE : IsGE R) {j k : ℕ} (hk : k ∈ nonSarymsakovPowers R)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    j ∈ nonSarymsakovPowers R := by
  refine ⟨hj1, fun hj_mem ↦ hk.2 ?_⟩
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact hj_mem
  · have hdecomp : k = j + (k - j) := (Nat.add_sub_of_le hjk).symm
    rw [hdecomp]
    exact pow_add_mem_sarymsakovClass_of_isGE hR hRGE hj_mem (by omega)

/-- For an SIA and `GE` matrix $R \in \mathcal{S}_n$, $K(R)$ is either empty or an initial segment
$\{1, \ldots, h_R\}$ (Section III, p. 2, l. 218). -/
theorem nonSarymsakovPowers_eq_empty_or_Icc {n : ℕ} [NeZero n]
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ rowStochastic ℝ (Fin n))
    (hRSIA : IsSIA R) (hRGE : IsGE R) :
    nonSarymsakovPowers R = ∅ ∨
      ∃ h_R : ℕ, 1 ≤ h_R ∧ nonSarymsakovPowers R = Set.Icc 1 h_R := by
  rcases Set.eq_empty_or_nonempty (nonSarymsakovPowers R) with hEmpty | hNe
  · exact Or.inl hEmpty
  · right
    have hFin : (nonSarymsakovPowers R).Finite :=
      finite_nonSarymsakovPowers hR hRSIA hRGE
    let S : Finset ℕ := hFin.toFinset
    have hSNe : S.Nonempty := by
      obtain ⟨x, hx⟩ := hNe
      exact ⟨x, hFin.mem_toFinset.mpr hx⟩
    let h_R : ℕ := S.max' hSNe
    have hh_R_mem : h_R ∈ nonSarymsakovPowers R :=
      hFin.mem_toFinset.mp (Finset.max'_mem S hSNe)
    refine ⟨h_R, hh_R_mem.1, Set.Subset.antisymm (fun k hk ↦ ?_) (fun k hk ↦ ?_)⟩
    · exact ⟨hk.1, Finset.le_max' S k (hFin.mem_toFinset.mpr hk)⟩
    · exact nonSarymsakovPowers_downward_closed hR hRGE hh_R_mem hk.1 hk.2

/-! ### 2. Theorem 1: Finite Representation, Semigroup Closure, and Consensus -/

/-- By Lemma 2(1), if $A \in \mathcal{T}_0$, then $\uparrow A \subseteq \mathcal{T}_0$
(Proof of Theorem 1, p. 2, l. 243). -/
theorem principalSupportUpper_subset_sarymsakovClass_of_mem_sarymsakovClass {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ SarymsakovClass n) :
    principalSupportUpper A ⊆ SarymsakovClass n := by
  rintro P ⟨hPstoch, hPA⟩
  exact ⟨hPstoch, IsGR.of_supportDominates (isRowAllowable_of_mem_rowStochastic hPstoch) hPA hA.2⟩

/-- **Theorem 1 (Finite representation)** (`\label{thm:upper}`, Equation (16)):
$\mathcal{U}(R) = \mathcal{T}_0 \cup \bigcup_{k \in K(R)} \uparrow R^k$. -/
theorem thm_upper_finite_representation {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    powerSupportUpperHull R =
      SarymsakovClass n ∪ ⋃ k ∈ nonSarymsakovPowers R, principalSupportUpper (R ^ k) := by
  ext P
  simp only [mem_powerSupportUpperHull_iff, Set.mem_union, Set.mem_iUnion,
    mem_nonSarymsakovPowers_iff, exists_prop]
  constructor
  · rintro (hP | ⟨k, hk1, hPk⟩)
    · exact Or.inl hP
    · by_cases hk : R ^ k ∈ SarymsakovClass n
      · exact Or.inl (principalSupportUpper_subset_sarymsakovClass_of_mem_sarymsakovClass hk hPk)
      · exact Or.inr ⟨k, ⟨hk1, hk⟩, hPk⟩
  · rintro (hP | ⟨k, ⟨hk1, _⟩, hPk⟩)
    · exact Or.inl hP
    · exact Or.inr ⟨k, hk1, hPk⟩

/-- Every matrix in $\mathcal{U}(R)$ is row-stochastic. -/
theorem powerSupportUpperHull_subset_rowStochastic {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    powerSupportUpperHull R ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  rintro P hP
  rw [mem_powerSupportUpperHull_iff] at hP
  rcases hP with hP | ⟨_, _, hP⟩
  · exact hP.1
  · exact hP.1

/-- If $R$ is `GE`, then every matrix $P \in \mathcal{U}(R)$ is `GE`
(Proof of Theorem 1, p. 2, l. 245). -/
theorem isGE_of_mem_powerSupportUpperHull {n : ℕ} {R P : Matrix (Fin n) (Fin n) ℝ}
    (hRGE : IsGE R) (hP : P ∈ powerSupportUpperHull R) : IsGE P := by
  rw [mem_powerSupportUpperHull_iff] at hP
  rcases hP with hP | ⟨k, hk1, hPstoch, hPRk⟩
  · exact isGE_of_isGR hP.2
  · exact IsGE.of_supportDominates (isRowAllowable_of_mem_rowStochastic hPstoch)
      hPRk (hRGE.pow hk1)

/-- Support dominance of products over powers of $R$: if $P \succeq R^a$ and $Q \succeq R^b$ with
$R, P, Q \ge 0$, then $PQ \succeq R^{a+b}$ (Equation (17)). -/
theorem supportDominates_mul_pow {n : ℕ} {R P Q : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsNonneg R) (hP : IsNonneg P) (hQ : IsNonneg Q) {a b : ℕ}
    (hPR : SupportDominates P (R ^ a)) (hQR : SupportDominates Q (R ^ b)) :
    SupportDominates (P * Q) (R ^ (a + b)) := by
  rw [pow_add]
  exact supportDominates_mul hP (isNonneg_pow hR a) hQ (isNonneg_pow hR b) hPR hQR

/-- **Theorem 1 (Semigroup closure)** (`\label{thm:upper}`, p. 2, l. 240, 245–250):
For $R \in \mathcal{S}_n$ with the `GE` property, $\mathcal{U}(R)$ is a matrix semigroup. -/
theorem thm_upper_isMatrixSemigroup {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ rowStochastic ℝ (Fin n)) (hRGE : IsGE R) :
    IsMatrixSemigroup (powerSupportUpperHull R) := by
  intro P Q hP hQ
  have hPstoch : P ∈ rowStochastic ℝ (Fin n) := powerSupportUpperHull_subset_rowStochastic R hP
  have hQstoch : Q ∈ rowStochastic ℝ (Fin n) := powerSupportUpperHull_subset_rowStochastic R hQ
  have hPQstoch : P * Q ∈ rowStochastic ℝ (Fin n) := Submonoid.mul_mem _ hPstoch hQstoch
  have hPGE : IsGE P := isGE_of_mem_powerSupportUpperHull hRGE hP
  have hQGE : IsGE Q := isGE_of_mem_powerSupportUpperHull hRGE hQ
  rw [mem_powerSupportUpperHull_iff] at hP hQ ⊢
  rcases hP with hPGR | ⟨a, ha1, _, hPRa⟩
  · left
    exact ⟨hPQstoch, isGR_of_supportDominates_mul_left
      (isNonneg_of_mem_rowStochastic hPQstoch) (supportDominates_refl _) hPGR.2 hQGE⟩
  · rcases hQ with hQGR | ⟨b, hb1, _, hQRb⟩
    · left
      exact ⟨hPQstoch, isGR_of_supportDominates_mul_right
        (isNonneg_of_mem_rowStochastic hPQstoch) (supportDominates_refl _) hPGE hQGR.2⟩
    · right
      refine ⟨a + b, by omega, hPQstoch, ?_⟩
      exact supportDominates_mul_pow (isNonneg_of_mem_rowStochastic hR)
        (isNonneg_of_mem_rowStochastic hPstoch) (isNonneg_of_mem_rowStochastic hQstoch)
        hPRa hQRb

/-- Every positive power of an SIA matrix $R \in \mathcal{S}_n$ is SIA
(Proof of Theorem 1, p. 2, l. 250). -/
theorem isSIA_pow {n : ℕ} [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ rowStochastic ℝ (Fin n)) (hRSIA : IsSIA R) {k : ℕ} (hk : 1 ≤ k) :
    IsSIA (R ^ k) := by
  have hRk : R ^ k ∈ rowStochastic ℝ (Fin n) := Submonoid.pow_mem _ hR k
  rw [isSIA_iff_exists_pow_isScrambling hRk]
  obtain ⟨m, hm1, hScr⟩ := (isSIA_iff_exists_pow_isScrambling hR).mp hRSIA
  refine ⟨m, hm1, ?_⟩
  rw [← pow_mul]
  have hkm : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
  have hdecomp : k * m = m + (k * m - m) := (Nat.add_sub_of_le hkm).symm
  rw [hdecomp, pow_add]
  exact isScrambling_mul_right_of_mem_rowStochastic
    (Submonoid.pow_mem _ hR m) (Submonoid.pow_mem _ hR (k * m - m)) hScr

/-- Every member of the Sarymsakov class $\mathcal{T}_0$ is SIA. -/
theorem isSIA_of_mem_sarymsakovClass {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ SarymsakovClass n) :
    IsSIA P := by
  have hn1 : 1 ≤ n := Nat.pos_of_neZero n
  rw [← fixedCoreBlockClass_self hn1] at hP
  exact isSIA_of_mem_fixedCoreBlockClass hP

/-- Every member of $\mathcal{U}(R)$ is SIA when $R \in \mathcal{S}_n$ is SIA
(Proof of Theorem 1, p. 2, l. 250). -/
theorem isSIA_of_mem_powerSupportUpperHull {n : ℕ} [NeZero n]
    {R P : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ rowStochastic ℝ (Fin n))
    (hRSIA : IsSIA R) (hP : P ∈ powerSupportUpperHull R) :
    IsSIA P := by
  rw [mem_powerSupportUpperHull_iff] at hP
  rcases hP with hP | ⟨k, hk1, hPstoch, hPRk⟩
  · exact isSIA_of_mem_sarymsakovClass hP
  · exact lem_support_part2 hPstoch (Submonoid.pow_mem _ hR k) hPRk
      (isSIA_pow hR hRSIA hk1)

private lemma list_prod_powerSupportUpperHull_dichotomy {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ rowStochastic ℝ (Fin n)) (hRGE : IsGE R)
    (L : List (Matrix (Fin n) (Fin n) ℝ)) (hL : ∀ A ∈ L, A ∈ powerSupportUpperHull R) :
    L.prod ∈ SarymsakovClass n ∨
      ∃ m : ℕ, L.length ≤ m ∧ L.prod ∈ rowStochastic ℝ (Fin n) ∧
        SupportDominates L.prod (R ^ m) := by
  induction L with
  | nil =>
    right
    exact ⟨0, le_rfl, Submonoid.one_mem _, by simp⟩
  | cons A T ih =>
    have hA : A ∈ powerSupportUpperHull R := hL A List.mem_cons_self
    have hT : ∀ B ∈ T, B ∈ powerSupportUpperHull R :=
      fun B hB ↦ hL B (List.mem_cons_of_mem A hB)
    have hAstoch : A ∈ rowStochastic ℝ (Fin n) :=
      powerSupportUpperHull_subset_rowStochastic R hA
    have hTstoch : T.prod ∈ rowStochastic ℝ (Fin n) :=
      list_prod_mem_rowStochastic fun B hB ↦
        powerSupportUpperHull_subset_rowStochastic R (hT B hB)
    have hATstoch : (A :: T).prod ∈ rowStochastic ℝ (Fin n) := by
      rw [List.prod_cons]
      exact Submonoid.mul_mem _ hAstoch hTstoch
    have hAGE : IsGE A := isGE_of_mem_powerSupportUpperHull hRGE hA
    rcases ih hT with hTGR | ⟨m, hm, _, hTRm⟩
    · left
      rw [List.prod_cons]
      exact ⟨hATstoch, isGR_of_supportDominates_mul_right
        (isNonneg_of_mem_rowStochastic hATstoch) (supportDominates_refl _) hAGE hTGR.2⟩
    · rw [mem_powerSupportUpperHull_iff] at hA
      rcases hA with hAGR | ⟨a, ha1, _, hARa⟩
      · left
        cases T with
        | nil => simpa using hAGR
        | cons B T' =>
          have hTpos : 1 ≤ m := le_trans (by simp) hm
          have hTGE : IsGE (B :: T').prod :=
            IsGE.of_supportDominates (isRowAllowable_of_mem_rowStochastic hTstoch)
              hTRm (hRGE.pow hTpos)
          rw [List.prod_cons]
          exact ⟨hATstoch, isGR_of_supportDominates_mul_left
            (isNonneg_of_mem_rowStochastic hATstoch) (supportDominates_refl _) hAGR.2 hTGE⟩
      · right
        rw [List.prod_cons, List.length_cons]
        refine ⟨a + m, by omega, hATstoch, ?_⟩
        exact supportDominates_mul_pow (isNonneg_of_mem_rowStochastic hR)
          (isNonneg_of_mem_rowStochastic hAstoch) (isNonneg_of_mem_rowStochastic hTstoch)
          hARa hTRm

private lemma prodSet_mul_subset {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) ℝ)) (a b : ℕ) :
    prodSet C (a * b) ⊆ prodSet (prodSet C b) a := by
  induction a with
  | zero =>
    rintro M ⟨L, hlen, _, rfl⟩
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hlen
    subst hlen
    exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | succ a ih =>
    rintro M ⟨L, hlen, hL, rfl⟩
    have hsplit : L = L.take b ++ L.drop b := (List.take_append_drop b L).symm
    have hlen' : L.length = a * b + b := by simpa [Nat.succ_mul] using hlen
    have hlen_take : (L.take b).length = b := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have hlen_drop : (L.drop b).length = a * b := by
      rw [List.length_drop, hlen']
      omega
    have htake_mem : (L.take b).prod ∈ prodSet C b :=
      ⟨L.take b, hlen_take, fun X hX ↦ hL X (List.mem_of_mem_take hX), rfl⟩
    have hdrop_mem : (L.drop b).prod ∈ prodSet C (a * b) :=
      ⟨L.drop b, hlen_drop, fun X hX ↦ hL X (List.mem_of_mem_drop hX), rfl⟩
    obtain ⟨L', hlen', hL', hprod'⟩ := ih hdrop_mem
    refine ⟨(L.take b).prod :: L', by simp [hlen'], ?_, ?_⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hXL'
      · exact htake_mem
      · exact hL' X hXL'
    · rw [List.prod_cons, hprod', ← List.prod_append, ← hsplit]

/-- **Theorem 1 (Compact subsets are consensus sets)** (`\label{thm:upper}`, p. 2, l. 240, 250–251):
For an SIA and `GE` matrix $R \in \mathcal{S}_n$, every compact subset
$\mathcal{P} \subseteq \mathcal{U}(R)$ is a consensus set. -/
theorem thm_upper_isConsensusSet {n : ℕ} [NeZero n]
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ rowStochastic ℝ (Fin n))
    (hRSIA : IsSIA R) (hRGE : IsGE R)
    {PSet : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hPU : PSet ⊆ powerSupportUpperHull R) (hComp : IsCompact PSet) :
    IsConsensusSet PSet := by
  obtain ⟨k₀, hk₀1, hk₀⟩ := exists_pow_mem_sarymsakovClass_of_isSIA_of_isGE hR hRSIA hRGE
  have hProdSary : prodSet (powerSupportUpperHull R) k₀ ⊆ SarymsakovClass n := by
    rintro M ⟨L, hlen, hL, rfl⟩
    rcases list_prod_powerSupportUpperHull_dichotomy hR hRGE L hL with hS | ⟨m, hm, hStoch, hDom⟩
    · exact hS
    · rw [hlen] at hm
      exact principalSupportUpper_subset_sarymsakovClass_of_mem_sarymsakovClass
        (hk₀ m hm) ⟨hStoch, hDom⟩
  have hn1 : 1 ≤ n := Nat.pos_of_neZero n
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · refine isConsensusSet_of_isCompact_of_prodSet_scrambling (h := 1) le_rfl
      (powerSupportUpperHull_subset_rowStochastic R) ?_ hPU hComp
    rintro M ⟨L, _, hL, rfl⟩
    have hStoch : L.prod ∈ rowStochastic ℝ (Fin 1) :=
      list_prod_mem_rowStochastic fun A hA ↦
        powerSupportUpperHull_subset_rowStochastic R (hL A hA)
    refine ⟨hStoch, isRowAllowable_of_mem_rowStochastic hStoch, fun i j ↦ ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    have h1 : L.prod 0 0 = 1 := by simpa using sum_row_of_mem_rowStochastic hStoch 0
    exact ⟨0, by linarith, by linarith⟩
  · have hh1 : 1 ≤ (n - 1) * k₀ := Nat.mul_pos (by omega) (by omega)
    refine isConsensusSet_of_isCompact_of_prodSet_scrambling hh1
      (powerSupportUpperHull_subset_rowStochastic R) ?_ hPU hComp
    calc prodSet (powerSupportUpperHull R) ((n - 1) * k₀)
        ⊆ prodSet (prodSet (powerSupportUpperHull R) k₀) (n - 1) :=
          prodSet_mul_subset (powerSupportUpperHull R) (n - 1) k₀
      _ ⊆ prodSet (SarymsakovClass n) (n - 1) := by
          rintro M ⟨L, hlen, hL, rfl⟩
          exact ⟨L, hlen, fun A hA ↦ hProdSary (hL A hA), rfl⟩
      _ ⊆ ScramblingStochasticClass n :=
          prodSet_sarymsakovClass_subset_scrambling hn2

/-- **Theorem 1 (Inclusion $\mathcal{E}(R) \subseteq \mathcal{U}(R)$)** (`\label{thm:upper}`,
p. 2, l. 240, 251):
The equal-pattern class $\mathcal{E}(R)$ is contained in the support upper hull $\mathcal{U}(R)$. -/
theorem equalPatternClass_subset_powerSupportUpperHull {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ) :
    equalPatternClass R ⊆ powerSupportUpperHull R := by
  intro P hP
  rw [mem_equalPatternClass_iff] at hP
  rw [mem_powerSupportUpperHull_iff]
  rcases hP with hP | ⟨k, hk, hPstoch, hSupp⟩
  · exact Or.inl hP
  · exact Or.inr ⟨k, hk.1, hPstoch, by rw [supportDominates_def, hSupp]⟩

/-- **Theorem 1 (Finite representation and closure)**:
For an SIA and `GE` matrix $R \in \mathcal{S}_n$:
1. $\mathcal{U}(R) = \mathcal{T}_0 \cup \bigcup_{k \in K(R)} \uparrow R^k$;
2. $\mathcal{U}(R)$ is a semigroup;
3. Every compact subset $\mathcal{P} \subseteq \mathcal{U}(R)$ is a consensus set;
4. $\mathcal{E}(R) \subseteq \mathcal{U}(R)$. -/
theorem thm_upper {n : ℕ} [NeZero n]
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ rowStochastic ℝ (Fin n))
    (hRSIA : IsSIA R) (hRGE : IsGE R) :
    (nonSarymsakovPowers R).Finite ∧
    powerSupportUpperHull R =
      (SarymsakovClass n ∪ ⋃ k ∈ nonSarymsakovPowers R, principalSupportUpper (R ^ k)) ∧
    IsMatrixSemigroup (powerSupportUpperHull R) ∧
    (∀ PSet : Set (Matrix (Fin n) (Fin n) ℝ),
      PSet ⊆ powerSupportUpperHull R → IsCompact PSet → IsConsensusSet PSet) ∧
    equalPatternClass R ⊆ powerSupportUpperHull R :=
  ⟨finite_nonSarymsakovPowers hR hRSIA hRGE,
   thm_upper_finite_representation R,
   thm_upper_isMatrixSemigroup hR hRGE,
   fun _ hPU hComp ↦ thm_upper_isConsensusSet hR hRSIA hRGE hPU hComp,
   equalPatternClass_subset_powerSupportUpperHull R⟩

/-! ### 3. Example 1: Strict Relaxation of Equal Supports -/

/-- The generator matrix $R$ of **Example 1** (`\label{ex:upper}`, Equation (18)):
$R = \begin{bmatrix} 1 & 0 & 0 \\ 1/2 & 1/2 & 0 \\ 0 & 1 & 0 \end{bmatrix}$. -/
noncomputable def exUpperR : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 2, 1 / 2, 0; 0, 1, 0]

/-- Definitional equation for `exUpperR`. -/
theorem exUpperR_def :
    exUpperR = !![1, 0, 0; 1 / 2, 1 / 2, 0; 0, 1, 0] := by rfl

/-- The support-enlarged matrix $P$ of **Example 1** (`\label{ex:upper}`, Equation (18)):
$P = \begin{bmatrix} 1 & 0 & 0 \\ 1/3 & 1/3 & 1/3 \\ 0 & 1 & 0 \end{bmatrix}$. -/
noncomputable def exUpperP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 3, 1 / 3, 1 / 3; 0, 1, 0]

/-- Definitional equation for `exUpperP`. -/
theorem exUpperP_def :
    exUpperP = !![1, 0, 0; 1 / 3, 1 / 3, 1 / 3; 0, 1, 0] := by rfl

/-- In **Example 1**, $R \in \mathcal{S}_3$. -/
theorem exUpperR_mem_rowStochastic : exUpperR ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exUpperR_def]
  · fin_cases i
    · simp [Fin.sum_univ_three, exUpperR_def]
    · simp [Fin.sum_univ_three, exUpperR_def]; norm_num
    · simp [Fin.sum_univ_three, exUpperR_def]

/-- In **Example 1**, $P \in \mathcal{S}_3$. -/
theorem exUpperP_mem_rowStochastic : exUpperP ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exUpperP_def]
  · fin_cases i
    · simp [Fin.sum_univ_three, exUpperP_def]
    · simp [Fin.sum_univ_three, exUpperP_def]; norm_num
    · simp [Fin.sum_univ_three, exUpperP_def]

private lemma zero_mem_consequentSet_exUpperR_of_zero_mem {I : Finset (Fin 3)}
    (h0 : (0 : Fin 3) ∈ I) : (0 : Fin 3) ∈ consequentSet exUpperR I :=
  mem_consequentSet_iff.mpr ⟨0, h0, by simp [exUpperR_def]⟩

private lemma zero_mem_consequentSet_exUpperR_of_one_mem {I : Finset (Fin 3)}
    (h1 : (1 : Fin 3) ∈ I) : (0 : Fin 3) ∈ consequentSet exUpperR I :=
  mem_consequentSet_iff.mpr ⟨1, h1, by simp [exUpperR_def]⟩

private lemma one_mem_consequentSet_exUpperR_of_one_mem {I : Finset (Fin 3)}
    (h1 : (1 : Fin 3) ∈ I) : (1 : Fin 3) ∈ consequentSet exUpperR I :=
  mem_consequentSet_iff.mpr ⟨1, h1, by simp [exUpperR_def]⟩

private lemma one_mem_consequentSet_exUpperR_of_two_mem {I : Finset (Fin 3)}
    (h2 : (2 : Fin 3) ∈ I) : (1 : Fin 3) ∈ consequentSet exUpperR I :=
  mem_consequentSet_iff.mpr ⟨2, h2, by simp [exUpperR_def]⟩

/-- In **Example 1**, $R$ satisfies the `GE` property. -/
theorem isGE_exUpperR : IsGE exUpperR := by
  refine ⟨isRowAllowable_of_mem_rowStochastic exUpperR_mem_rowStochastic,
    fun I J hIJ hI hJ hDisj ↦ ?_⟩
  have hnot1 : (1 : Fin 3) ∉ I ∧ (1 : Fin 3) ∉ J := by
    constructor
    · intro h1I
      have h0FI := zero_mem_consequentSet_exUpperR_of_one_mem h1I
      have h1FI := one_mem_consequentSet_exUpperR_of_one_mem h1I
      obtain ⟨j, hj⟩ := hJ
      fin_cases j
      · exact Finset.disjoint_left.mp hDisj h0FI
          (zero_mem_consequentSet_exUpperR_of_zero_mem hj)
      · exact Finset.disjoint_left.mp hDisj h0FI
          (zero_mem_consequentSet_exUpperR_of_one_mem hj)
      · exact Finset.disjoint_left.mp hDisj h1FI
          (one_mem_consequentSet_exUpperR_of_two_mem hj)
    · intro h1J
      have h0FJ := zero_mem_consequentSet_exUpperR_of_one_mem h1J
      have h1FJ := one_mem_consequentSet_exUpperR_of_one_mem h1J
      obtain ⟨i, hi⟩ := hI
      fin_cases i
      · exact Finset.disjoint_left.mp hDisj
          (zero_mem_consequentSet_exUpperR_of_zero_mem hi) h0FJ
      · exact Finset.disjoint_left.mp hDisj
          (zero_mem_consequentSet_exUpperR_of_one_mem hi) h0FJ
      · exact Finset.disjoint_left.mp hDisj
          (one_mem_consequentSet_exUpperR_of_two_mem hi) h1FJ
  have hSub : I ∪ J ⊆ ({0, 2} : Finset (Fin 3)) := by
    intro x hx
    fin_cases x
    · simp
    · rcases Finset.mem_union.mp hx with hxI | hxJ
      · exact False.elim (hnot1.1 hxI)
      · exact False.elim (hnot1.2 hxJ)
    · simp
  have hcard_le : (I ∪ J).card ≤ 2 :=
    (Finset.card_le_card hSub).trans (by decide)
  have hFI : (consequentSet exUpperR I).Nonempty :=
    consequentSet_nonempty_of_isRowAllowable
      (isRowAllowable_of_mem_rowStochastic exUpperR_mem_rowStochastic) hI
  have hFJ : (consequentSet exUpperR J).Nonempty :=
    consequentSet_nonempty_of_isRowAllowable
      (isRowAllowable_of_mem_rowStochastic exUpperR_mem_rowStochastic) hJ
  have hcard_ge : 2 ≤ (consequentSet exUpperR I ∪ consequentSet exUpperR J).card := by
    rw [Finset.card_union_of_disjoint hDisj]
    have h1 : 1 ≤ (consequentSet exUpperR I).card := Finset.Nonempty.card_pos hFI
    have h2 : 1 ≤ (consequentSet exUpperR J).card := Finset.Nonempty.card_pos hFJ
    omega
  exact hcard_le.trans hcard_ge

/-- Consequent set $F_R(\{0\}) = \{0\}$ in **Example 1** (1-indexed $I = \{1\}$). -/
theorem consequentSet_exUpperR_singleton_zero :
    consequentSet exUpperR {0} = {0} := by
  ext j
  simp only [mem_consequentSet_iff, Finset.mem_singleton, exists_eq_left]
  fin_cases j <;> simp [exUpperR_def]

/-- Consequent set $F_R(\{2\}) = \{1\}$ in **Example 1** (1-indexed $J = \{3\}$). -/
theorem consequentSet_exUpperR_singleton_two :
    consequentSet exUpperR {2} = {1} := by
  ext j
  simp only [mem_consequentSet_iff, Finset.mem_singleton, exists_eq_left]
  fin_cases j <;> simp [exUpperR_def]

/-- In **Example 1**, $R$ is not `GR`, hence $R \notin \mathcal{T}_0$. -/
theorem not_isGR_exUpperR : ¬IsGR exUpperR := by
  intro hGR
  have hDisjIJ : Disjoint ({0} : Finset (Fin 3)) {2} := by decide
  have hDisjF : Disjoint (consequentSet exUpperR {0}) (consequentSet exUpperR {2}) := by
    rw [consequentSet_exUpperR_singleton_zero, consequentSet_exUpperR_singleton_two]
    decide
  have hlt := hGR.2 {0} {2} hDisjIJ (Finset.singleton_nonempty 0)
    (Finset.singleton_nonempty 2) hDisjF
  rw [consequentSet_exUpperR_singleton_zero, consequentSet_exUpperR_singleton_two] at hlt
  revert hlt
  decide

/-- In **Example 1**, $R \notin \mathcal{T}_0$. -/
theorem exUpperR_not_mem_sarymsakovClass : exUpperR ∉ SarymsakovClass 3 :=
  fun h ↦ not_isGR_exUpperR h.2

/-- In **Example 1**, $R^2$ is scrambling. -/
theorem isScrambling_exUpperR_sq : IsScrambling (exUpperR ^ 2) := by
  have hStoch : exUpperR ^ 2 ∈ rowStochastic ℝ (Fin 3) :=
    Submonoid.pow_mem _ exUpperR_mem_rowStochastic 2
  have hcol0 : ∀ i : Fin 3, 0 < (exUpperR ^ 2) i 0 := by
    intro i
    fin_cases i
    · simp [sq, Matrix.mul_apply, Fin.sum_univ_three, exUpperR_def]
    · simp [sq, Matrix.mul_apply, Fin.sum_univ_three, exUpperR_def]; norm_num
    · simp [sq, Matrix.mul_apply, Fin.sum_univ_three, exUpperR_def]
  exact ⟨isRowAllowable_of_mem_rowStochastic hStoch, fun i j ↦ ⟨0, hcol0 i, hcol0 j⟩⟩

/-- In **Example 1**, $R$ is SIA. -/
theorem isSIA_exUpperR : IsSIA exUpperR :=
  (isSIA_iff_exists_pow_isScrambling exUpperR_mem_rowStochastic).mpr
    ⟨2, by omega, isScrambling_exUpperR_sq⟩

/-- In **Example 1**, $K(R) = \{1\}$. -/
theorem nonSarymsakovPowers_exUpperR : nonSarymsakovPowers exUpperR = {1} := by
  ext k
  simp only [mem_nonSarymsakovPowers_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk1, hkNot⟩
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have hR2 : exUpperR ^ 2 ∈ SarymsakovClass 3 :=
      ⟨Submonoid.pow_mem _ exUpperR_mem_rowStochastic 2,
       isGR_of_isScrambling isScrambling_exUpperR_sq⟩
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · exact hkNot hR2
    · have hdecomp : k = 2 + (k - 2) := (Nat.add_sub_of_le hk2).symm
      rw [hdecomp] at hkNot
      exact hkNot (pow_add_mem_sarymsakovClass_of_isGE
        exUpperR_mem_rowStochastic isGE_exUpperR hR2 (by omega))
  · rintro rfl
    exact ⟨le_rfl, by simpa using exUpperR_not_mem_sarymsakovClass⟩

/-- In **Example 1**, $P \succeq R$. -/
theorem supportDominates_exUpperP_exUpperR : SupportDominates exUpperP exUpperR := by
  rw [supportDominates_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [exUpperR_def, exUpperP_def] at hij ⊢

/-- In **Example 1**, $\mathrm{supp}(P) \neq \mathrm{supp}(R)$. -/
theorem matrixSupport_exUpperP_ne_matrixSupport_exUpperR :
    matrixSupport exUpperP ≠ matrixSupport exUpperR := by
  intro hEq
  have hmem : ((1 : Fin 3), (2 : Fin 3)) ∈ matrixSupport exUpperP := by
    simp [mem_matrixSupport_iff, exUpperP_def]
  rw [hEq] at hmem
  simp [mem_matrixSupport_iff, exUpperR_def] at hmem

/-- In **Example 1**, for $I = \{0\}$ (1-indexed $\{1\}$), $F_P(I) = \{0\}$. -/
theorem consequentSet_exUpperP_singleton_zero :
    consequentSet exUpperP {0} = {0} := by
  ext j
  simp only [mem_consequentSet_iff, Finset.mem_singleton, exists_eq_left]
  fin_cases j <;> simp [exUpperP_def]

/-- In **Example 1**, for $J = \{2\}$ (1-indexed $\{3\}$), $F_P(J) = \{1\}$. -/
theorem consequentSet_exUpperP_singleton_two :
    consequentSet exUpperP {2} = {1} := by
  ext j
  simp only [mem_consequentSet_iff, Finset.mem_singleton, exists_eq_left]
  fin_cases j <;> simp [exUpperP_def]

/-- In **Example 1**, $P$ is not `GR`, hence $P \notin \mathcal{T}_0$. -/
theorem exUpperP_not_mem_sarymsakovClass : exUpperP ∉ SarymsakovClass 3 := by
  rintro ⟨_, hGR⟩
  have hDisjIJ : Disjoint ({0} : Finset (Fin 3)) {2} := by decide
  have hDisjF : Disjoint (consequentSet exUpperP {0}) (consequentSet exUpperP {2}) := by
    rw [consequentSet_exUpperP_singleton_zero, consequentSet_exUpperP_singleton_two]
    decide
  have hlt := hGR.2 {0} {2} hDisjIJ (Finset.singleton_nonempty 0)
    (Finset.singleton_nonempty 2) hDisjF
  rw [consequentSet_exUpperP_singleton_zero, consequentSet_exUpperP_singleton_two] at hlt
  revert hlt
  decide

/-- In **Example 1**, $P \in \mathcal{U}(R)$. -/
theorem exUpperP_mem_powerSupportUpperHull :
    exUpperP ∈ powerSupportUpperHull exUpperR := by
  rw [mem_powerSupportUpperHull_iff]
  right
  refine ⟨1, le_rfl, exUpperP_mem_rowStochastic, ?_⟩
  simpa using supportDominates_exUpperP_exUpperR

/-- In **Example 1**, $P \notin \mathcal{E}(R)$. -/
theorem exUpperP_not_mem_equalPatternClass :
    exUpperP ∉ equalPatternClass exUpperR := by
  rw [mem_equalPatternClass_iff, nonSarymsakovPowers_exUpperR]
  rintro (hSary | ⟨k, hk, _, hSupp⟩)
  · exact exUpperP_not_mem_sarymsakovClass hSary
  · rw [Set.mem_singleton_iff] at hk
    subst hk
    rw [pow_one] at hSupp
    exact matrixSupport_exUpperP_ne_matrixSupport_exUpperR hSupp

/-- **Example 1**: Strict inclusion
$\mathcal{E}(R) \subsetneq \mathcal{U}(R)$ for the matrices $R$ and $P$ of Equation (18). -/
theorem equalPatternClass_ssubset_powerSupportUpperHull_exUpperR :
    equalPatternClass exUpperR ⊂ powerSupportUpperHull exUpperR :=
  ⟨equalPatternClass_subset_powerSupportUpperHull exUpperR,
   fun hSub ↦ exUpperP_not_mem_equalPatternClass (hSub exUpperP_mem_powerSupportUpperHull)⟩

/-! ### 4. Remark 2: Interpretation of the Support Enlargement -/

/-- **Remark 2 (`Interpretation of the support enlargement`, p. 3, l. 268–269)**:
If $P$ and $Q$ are row-stochastic and $P = Q + A$ with $A \ge 0$, then $A \mathbf{1} =
P \mathbf{1} - Q \mathbf{1} = 0$ and nonnegativity forces $A = 0$. -/
theorem eq_zero_of_mem_rowStochastic_add_isNonneg {n : ℕ}
    {P Q A : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) (hQ : Q ∈ rowStochastic ℝ (Fin n))
    (hA : IsNonneg A) (hPQA : P = Q + A) :
    A = 0 := by
  ext i j
  have hrow : ∑ k : Fin n, A i k = 0 := by
    have hPsum : ∑ k : Fin n, P i k = 1 := sum_row_of_mem_rowStochastic hP i
    have hQsum : ∑ k : Fin n, Q i k = 1 := sum_row_of_mem_rowStochastic hQ i
    rw [hPQA] at hPsum
    simp only [Matrix.add_apply, Finset.sum_add_distrib] at hPsum
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hA i k).mp hrow j (Finset.mem_univ j)

/-- Specialization of **Remark 2** to powers $R^k$: if $P, R \in \mathcal{S}_n$ and
$P = R^k + A$ with $A \ge 0$, then $A = 0$. -/
theorem eq_zero_of_mem_rowStochastic_eq_pow_add_isNonneg {n : ℕ}
    {P R A : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) (hR : R ∈ rowStochastic ℝ (Fin n))
    (k : ℕ) (hA : IsNonneg A) (hPRA : P = R ^ k + A) :
    A = 0 :=
  eq_zero_of_mem_rowStochastic_add_isNonneg hP (Submonoid.pow_mem _ hR k) hA hPRA

end Papers.arxiv_2609_05050
