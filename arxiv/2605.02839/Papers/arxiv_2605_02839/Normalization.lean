module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02839.Defs
public import Papers.arxiv_2605_02839.ThreeOperators

/-!
# Normalization Procedure and Recursive Operators $\Lambda_s$

Formalization of Sections 4 and 5 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839` v2): ordered compositions `comps`, formal Lie exponential `lieExp`
(eq. (4.1)), homogeneous expansion (`normPsi`, `normTheta`, `homPart_lieExp_eq`,
eq. (4.2)), Birkhoff normalization (`PhiTrue`, `FNorm`, `NNorm`,
`birkhoff_normalization_eq`, eq. (4.3)), recursive equation `PhiTrue_eq_eq4_4`
(eq. (4.4)), homogeneous evaluation `homEval` (eq. (5.1)),
recursive $s$-linear operators `opLambdaTrue` (`opLambdaTrue_one`, `opLambdaTrue_succ_succ_add`,
eq. (5.3)), and Lemma 5.1 (`lem_Lambda`, `lem_Lambda_true`, eq. (5.2)).

The marked-tree expansion (Theorem 3, eq. (2.7), Lemma 8.1) is formalized in `TreeExpansion.lean`.
All proofs use standard Lean axioms only.
-/
namespace Papers.arxiv_2605_02839
open scoped BigOperators
open MvPowerSeries
public section
variable {n : ℕ}

/-! ## 1. Compositions, Iterated Brackets, and Homogeneity / Order Bounds -/
private theorem list_sum_ge_mul_length {minVal : ℕ} {l : List ℕ} (hmin : ∀ a ∈ l, minVal ≤ a) :
    l.length * minVal ≤ l.sum := by
  induction l with | nil => simp | cons a r ih =>
    have := hmin a (by simp); have := ih fun x hx => hmin x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]; nlinarith
private theorem mem_list_add_mul_le_sum {minVal : ℕ} {l : List ℕ}
    (hmin : ∀ x ∈ l, minVal ≤ x) {a : ℕ} (ha : a ∈ l) : (l.length - 1) * minVal + a ≤ l.sum := by
  rcases List.append_of_mem ha with ⟨l₁, l₂, rfl⟩
  have h1 := list_sum_ge_mul_length (l := l₁) fun x hx => hmin x (by simp [hx])
  have h2 := list_sum_ge_mul_length (l := l₂) fun x hx => hmin x (by simp [hx])
  simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]
  rw [show l₁.length + (l₂.length + 1) - 1 = l₁.length + l₂.length by omega, Nat.add_mul]; omega
/-- Ordered compositions of `total` into `k` parts, each at least `minVal`. -/
def comps (minVal : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, total => if total = 0 then {[]} else ∅
  | k + 1, total =>
    (Finset.Icc minVal total).biUnion fun a => (comps minVal k (total - a)).image (a :: ·)
@[simp] theorem mem_comps_iff (minVal k total : ℕ) (l : List ℕ) :
    l ∈ comps minVal k total ↔ l.length = k ∧ l.sum = total ∧ ∀ a ∈ l, minVal ≤ a := by
  induction k generalizing total l with
  | zero =>
    simp only [comps]
    cases l with | nil => split_ifs with h <;> simp [h, Ne.symm] | cons _ _ => split_ifs <;> simp
  | succ k ih =>
    simp only [comps, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, ih]
    cases l with | nil => simp | cons a rest =>
      refine ⟨fun ⟨a', ⟨ha1, ha2⟩, rest', ⟨hl, hs, hm⟩, hc⟩ => ?_, fun ⟨hl, hs, hm⟩ => ?_⟩
      · rcases List.cons.inj hc with ⟨rfl, rfl⟩
        exact ⟨by simp [hl], by simp [hs]; omega,
          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha1) (hm x)⟩
      · simp only [List.length_cons, Nat.add_right_cancel_iff, List.sum_cons] at hl hs
        exact ⟨a, ⟨hm a (by simp), by omega⟩, rest,
          ⟨hl, by omega, fun x hx => hm x (List.mem_cons_of_mem a hx)⟩, rfl⟩
theorem comps_zero (minVal total : ℕ) :
    comps minVal 0 total = if total = 0 then {[]} else ∅ := by rfl
theorem comps_one (minVal total : ℕ) :
    comps minVal 1 total = if minVal ≤ total then {[total]} else ∅ := by
  ext l; rw [mem_comps_iff]
  split_ifs with h <;> rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp <;> omega
private theorem comps_eq_empty_of_lt {minVal k total : ℕ} (h : total < k * minVal) :
    comps minVal k total = ∅ := by
  ext l; simp only [mem_comps_iff, Finset.notMem_empty, iff_false]
  rintro ⟨rfl, rfl, hmin⟩; have := list_sum_ge_mul_length hmin; omega
private theorem sum_Icc_comps_subset {M : Type*} [AddCommMonoid M] {minVal r a b c d : ℕ}
    {g : ℕ → ℕ} {f : ℕ → List ℕ → M} (hac : c ≤ a) (hbd : b ≤ d)
    (h : ∀ x, c ≤ x → x ≤ d → ¬(a ≤ x ∧ x ≤ b) → g x < r * minVal) :
    ∑ x ∈ Finset.Icc a b, ∑ l ∈ comps minVal r (g x), f x l =
      ∑ x ∈ Finset.Icc c d, ∑ l ∈ comps minVal r (g x), f x l :=
  Finset.sum_subset (Finset.Icc_subset_Icc hac hbd) fun x hx hnot => by
    simp only [Finset.mem_Icc] at hx hnot
    rw [comps_eq_empty_of_lt (h x hx.1 hx.2 hnot), Finset.sum_empty]
private theorem sum_Icc_rev {M : Type*} [AddCommMonoid M] {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℕ → M) : ∑ x ∈ Finset.Icc a b, f x = ∑ y ∈ Finset.Icc (c - b) (c - a), f (c - y) :=
  Finset.sum_nbij' (c - ·) (c - ·) (fun _ h => by simp only [Finset.mem_Icc] at h ⊢; omega)
    (fun _ h => by simp only [Finset.mem_Icc] at h ⊢; omega)
    (fun _ h => by simp only [Finset.mem_Icc] at h; omega)
    (fun _ h => by simp only [Finset.mem_Icc] at h; omega)
    (fun _ h => by simp only [Finset.mem_Icc] at h; congr 1; omega)
private theorem sum_Icc_shift {M : Type*} [AddCommMonoid M] {a b d : ℕ} (f : ℕ → M) :
    ∑ x ∈ Finset.Icc a b, f x = ∑ y ∈ Finset.Icc (a + d) (b + d), f (y - d) :=
  Finset.sum_nbij' (· + d) (· - d) (fun _ h => by simp only [Finset.mem_Icc] at h ⊢; omega)
    (fun _ h => by simp only [Finset.mem_Icc] at h ⊢; omega) (fun _ _ => by omega)
    (fun _ h => by simp only [Finset.mem_Icc] at h; omega) (fun _ _ => by simp)
private theorem sum_biUnion_cons {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) (T : α → Finset (List α)) (f : List α → M) :
    ∑ l ∈ S.biUnion (fun a => (T a).image (a :: ·)), f l =
      ∑ a ∈ S, ∑ rest ∈ T a, f (a :: rest) := by
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_image fun _ _ _ _ h => (List.cons.inj h).2
  · intro a _ b _ hab; refine Finset.disjoint_left.mpr fun l hla hlb => ?_
    rcases Finset.mem_image.mp hla with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hlb with ⟨_, _, h⟩; exact hab (List.cons.inj h).1.symm
private theorem sum_comps_add {M : Type*} [AddCommMonoid M]
    (minVal s₁ s₂ total : ℕ) (f : List ℕ → M) :
    ∑ l ∈ comps minVal (s₁ + s₂) total, f l = ∑ k₁ ∈ Finset.Icc 0 total,
      ∑ l₁ ∈ comps minVal s₁ k₁, ∑ l₂ ∈ comps minVal s₂ (total - k₁), f (l₁ ++ l₂) := by
  rw [show ∑ k₁ ∈ Finset.Icc 0 total, ∑ l₁ ∈ comps minVal s₁ k₁,
      ∑ l₂ ∈ comps minVal s₂ (total - k₁), f (l₁ ++ l₂) =
      ∑ x ∈ ((Finset.Icc 0 total).sigma fun k₁ =>
        comps minVal s₁ k₁ ×ˢ comps minVal s₂ (total - k₁)), f (x.2.1 ++ x.2.2) by
    symm; rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_product' _ _ (fun a b => f (a ++ b))]
  refine Finset.sum_bij (fun l _ => ⟨(l.take s₁).sum, (l.take s₁, l.drop s₁)⟩) ?_ ?_ ?_
    fun l _ => by rw [List.take_append_drop]
  · intro l hl; rcases (mem_comps_iff minVal (s₁ + s₂) total l).mp hl with ⟨hl, hs, hm⟩
    have : (l.take s₁).sum + (l.drop s₁).sum = total := by
      rw [← List.sum_append, List.take_append_drop, hs]
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_comps_iff]
    exact ⟨⟨Nat.zero_le _, by omega⟩,
      ⟨by rw [List.length_take, hl]; omega, trivial, fun a ha => hm a (List.mem_of_mem_take ha)⟩,
      ⟨by rw [List.length_drop, hl]; omega, by omega, fun a ha => hm a (List.mem_of_mem_drop ha)⟩⟩
  · intro l₁ _ l₂ _ h; simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    rw [← List.take_append_drop s₁ l₁, ← List.take_append_drop s₁ l₂, h.2.1, h.2.2]
  · rintro ⟨k₁, ⟨l₁, l₂⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_comps_iff] at hx
    rcases hx with ⟨⟨_, hk₁⟩, ⟨hl₁, hs₁, hm₁⟩, ⟨hl₂, hs₂, hm₂⟩⟩
    refine ⟨l₁ ++ l₂, (mem_comps_iff _ _ _ _).mpr ⟨by simp [hl₁, hl₂], by simp [hs₁, hs₂]; omega,
      fun a ha => (List.mem_append.mp ha).elim (hm₁ a) (hm₂ a)⟩, ?_⟩
    simp only [show (l₁ ++ l₂).take s₁ = l₁ by rw [← hl₁, List.take_left],
      show (l₁ ++ l₂).drop s₁ = l₂ by rw [← hl₁, List.drop_left], hs₁]
/-- Iterated adjoint action $\mathrm{ad}_F^k(G) = \{F, \{F, \ldots \{F, G\}\ldots\}\}$. -/
noncomputable def adIter (F : FormalSeries n) : ℕ → FormalSeries n → FormalSeries n
  | 0, G => G | k + 1, G => poissonBracket F (adIter F k G)
@[simp] theorem adIter_zero (F G : FormalSeries n) : adIter F 0 G = G := by rfl
@[simp] theorem adIter_succ (F : FormalSeries n) (k : ℕ) (G : FormalSeries n) :
    adIter F (k + 1) G = poissonBracket F (adIter F k G) := by rfl
theorem adIter_add_right (F : FormalSeries n) (k : ℕ) (G₁ G₂ : FormalSeries n) :
    adIter F k (G₁ + G₂) = adIter F k G₁ + adIter F k G₂ := by
  induction k with | zero => rfl | succ k ih => rw [adIter_succ, ih, poissonBracket_add_right]; rfl
/-- Nested Poisson bracket $\{F_{j_1}, \{F_{j_2}, \ldots \{F_{j_k}, G\}\ldots\}\}$. -/
noncomputable def nestBracket (Fseq : ℕ → FormalSeries n) :
    List ℕ → FormalSeries n → FormalSeries n
  | [], G => G | j :: js, G => poissonBracket (Fseq j) (nestBracket Fseq js G)
@[simp] theorem nestBracket_nil (Fseq : ℕ → FormalSeries n) (G : FormalSeries n) :
    nestBracket Fseq [] G = G := by rfl
@[simp] theorem nestBracket_cons (Fseq : ℕ → FormalSeries n) (j : ℕ) (js : List ℕ)
    (G : FormalSeries n) :
    nestBracket Fseq (j :: js) G = poissonBracket (Fseq j) (nestBracket Fseq js G) := by rfl
/-- Nested Poisson bracket $\{F_{j_1}, \{\cdots, \{F_{j_{r-1}}, G_{j_r}\}\cdots\}\}$. -/
noncomputable def nestBracketLast (Fseq Gseq : ℕ → FormalSeries n) : List ℕ → FormalSeries n
  | [] => 0 | [j] => Gseq j
  | j :: j' :: js => poissonBracket (Fseq j) (nestBracketLast Fseq Gseq (j' :: js))
theorem poissonBracket_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → FormalSeries n) (G : FormalSeries n) :
    poissonBracket (∑ i ∈ s, f i) G = ∑ i ∈ s, poissonBracket (f i) G := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha, poissonBracket_add_left, ih, Finset.sum_insert ha]
theorem poissonBracket_sum_right {ι : Type*} (s : Finset ι)
    (F : FormalSeries n) (g : ι → FormalSeries n) :
    poissonBracket F (∑ i ∈ s, g i) = ∑ i ∈ s, poissonBracket F (g i) := by
  rw [poissonBracket_swap, poissonBracket_sum_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => (poissonBracket_swap _ _).symm
private theorem totalDeg_single_one (v : PhaseVar n) : totalDeg (Finsupp.single v 1) = 1 := by
  rcases v with j | j <;> simp
private theorem coeff_poissonBracket_eq_zero_of {F G : FormalSeries n} {d : PhaseVar n →₀ ℕ}
    (h : ∀ p ∈ Finset.antidiagonal d, ∀ v₁ v₂ : PhaseVar n,
      coeff (p.1 + Finsupp.single v₁ 1) F = 0 ∨ coeff (p.2 + Finsupp.single v₂ 1) G = 0) :
    coeff d (poissonBracket F G) = 0 := by
  classical
  have hmul : ∀ v₁ v₂ : PhaseVar n,
      coeff d (MvPowerSeries.pderiv v₁ F * MvPowerSeries.pderiv v₂ G) = 0 := fun v₁ v₂ => by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
    rcases h p hp v₁ v₂ with h1 | h2 <;> simp [*]
  rw [poissonBracket_def, map_sum]
  exact Finset.sum_eq_zero fun _ _ => by simp [pderivY_apply, pderivX_apply, hmul]
/-- Homogeneity of the Poisson bracket: $\{F, G\}$ has degree $a + b - 2$. -/
theorem isHomogeneousDeg_poissonBracket {a b : ℕ} {F G : FormalSeries n}
    (hF : IsHomogeneousDeg a F) (hG : IsHomogeneousDeg b G) :
    IsHomogeneousDeg (a + b - 2) (poissonBracket F G) := by
  rw [isHomogeneousDeg_iff] at hF hG ⊢
  refine fun d hd => coeff_poissonBracket_eq_zero_of fun p hp _ _ => ?_
  have : totalDeg p.1 + totalDeg p.2 = totalDeg d := by
    rw [← totalDeg_add, Finset.mem_antidiagonal.mp hp]
  by_cases h1 : totalDeg p.1 + 1 = a
  · exact Or.inr (hG _ (by rw [totalDeg_add, totalDeg_single_one]; omega))
  · exact Or.inl (hF _ (by rw [totalDeg_add, totalDeg_single_one]; omega))
theorem poissonBracket_eq_zero_of_isHomogeneousDeg_zero_left {F G : FormalSeries n}
    (hF : IsHomogeneousDeg 0 F) : poissonBracket F G = 0 := by
  rw [isHomogeneousDeg_iff] at hF; ext d; rw [map_zero]
  exact coeff_poissonBracket_eq_zero_of fun _ _ _ _ =>
    Or.inl (hF _ (by rw [totalDeg_add, totalDeg_single_one]; omega))
theorem poissonBracket_eq_zero_of_isHomogeneousDeg_zero_right {F G : FormalSeries n}
    (hG : IsHomogeneousDeg 0 G) : poissonBracket F G = 0 := by
  rw [poissonBracket_swap, poissonBracket_eq_zero_of_isHomogeneousDeg_zero_left hG, neg_zero]
/-- Order lower bound for $\{F, G\}$: $F = O_a, G = O_b \implies \{F, G\} = O_{a+b-2}$. -/
theorem coeff_poissonBracket_eq_zero_of_lt {a b : ℕ} {F G : FormalSeries n}
    (hF : ∀ e : PhaseVar n →₀ ℕ, totalDeg e < a → coeff e F = 0)
    (hG : ∀ e : PhaseVar n →₀ ℕ, totalDeg e < b → coeff e G = 0)
    {d : PhaseVar n →₀ ℕ} (hd : totalDeg d + 2 < a + b) : coeff d (poissonBracket F G) = 0 :=
  coeff_poissonBracket_eq_zero_of fun p hp _ _ => by
    have : totalDeg p.1 + totalDeg p.2 = totalDeg d := by
      rw [← totalDeg_add, Finset.mem_antidiagonal.mp hp]
    by_cases h1 : totalDeg p.1 + 1 < a
    · exact Or.inl (hF _ (by rw [totalDeg_add, totalDeg_single_one]; omega))
    · exact Or.inr (hG _ (by rw [totalDeg_add, totalDeg_single_one]; omega))
/-- Order lower bound for iterated adjoints: $F \in \mathcal{F}, G = O_r \implies
\mathrm{ad}_F^k(G) = O_{r+k}$. -/
theorem coeff_adIter_eq_zero_of_lt {F G : FormalSeries n} (hF : F ∈ HigherOrderSeries n) {r : ℕ}
    (hG : ∀ e : PhaseVar n →₀ ℕ, totalDeg e < r → coeff e G = 0)
    (k : ℕ) {d : PhaseVar n →₀ ℕ} (hd : totalDeg d < r + k) : coeff d (adIter F k G) = 0 := by
  induction k generalizing d with | zero => exact hG d (by simpa using hd) | succ k ih =>
    exact coeff_poissonBracket_eq_zero_of_lt (mem_higherOrderSeries_iff.mp hF) (fun _ => ih)
      (by omega)
theorem isHomogeneousDeg_quadHamiltonian (lam : Fin n → ℂ) :
    IsHomogeneousDeg 2 (quadHamiltonian lam) := by
  rw [isHomogeneousDeg_iff]; intro d hd; rw [quadHamiltonian_def, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, smul_eq_mul, varX_def, varY_def, MvPowerSeries.X_def, MvPowerSeries.X_def,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial, ite_eq_right_iff.mpr fun h =>
      (hd (by rw [h, totalDeg_add, totalDeg_single_inl, totalDeg_single_inr])).elim, mul_zero]
theorem isHomogeneousDeg_zero (m : ℕ) : IsHomogeneousDeg m (0 : FormalSeries n) :=
  (isHomogeneousDeg_iff m 0).mpr fun _ _ => map_zero _
theorem isHomogeneousDeg_add {m : ℕ} {F G : FormalSeries n}
    (hF : IsHomogeneousDeg m F) (hG : IsHomogeneousDeg m G) : IsHomogeneousDeg m (F + G) :=
  (isHomogeneousDeg_iff m _).mpr fun d hd => by
    rw [map_add, (isHomogeneousDeg_iff m _).mp hF d hd, (isHomogeneousDeg_iff m _).mp hG d hd,
      add_zero]
theorem isHomogeneousDeg_smul {m : ℕ} (c : ℂ) {F : FormalSeries n}
    (hF : IsHomogeneousDeg m F) : IsHomogeneousDeg m (c • F) :=
  (isHomogeneousDeg_iff m _).mpr fun d hd => by
    rw [map_smul, (isHomogeneousDeg_iff m _).mp hF d hd, smul_zero]
theorem isHomogeneousDeg_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → FormalSeries n)
    (hf : ∀ i ∈ s, IsHomogeneousDeg m (f i)) : IsHomogeneousDeg m (∑ i ∈ s, f i) :=
  (isHomogeneousDeg_iff m _).mpr fun d hd => by
    rw [map_sum]; exact Finset.sum_eq_zero fun i hi => (isHomogeneousDeg_iff m _).mp (hf i hi) d hd
theorem homPart_eq_self_of_isHomogeneousDeg {m : ℕ} {F : FormalSeries n}
    (hF : IsHomogeneousDeg m F) : homPart m F = F := by
  ext d; rw [coeff_homPart]
  split_ifs with h <;> [rfl; exact ((isHomogeneousDeg_iff m F).mp hF d h).symm]
theorem homPart_eq_zero_of_isHomogeneousDeg_ne {m k : ℕ} {F : FormalSeries n}
    (hF : IsHomogeneousDeg k F) (hne : m ≠ k) : homPart m F = 0 := by
  ext d; rw [coeff_homPart, map_zero]
  split_ifs with h <;> [exact (isHomogeneousDeg_iff k F).mp hF d (by omega); rfl]
private theorem homPart_eq_zero_of_coeff_zero {m : ℕ} {F : FormalSeries n}
    (h : ∀ d, totalDeg d = m → coeff d F = 0) : homPart m F = 0 := by
  ext d; rw [coeff_homPart, map_zero]; split_ifs with hd <;> [exact h d hd; rfl]

/-! ## 2. Formal Lie Exponential `lieExp` and Homogeneous Expansion (Section 4) -/

/-- Formal Lie exponential $e^{\{F, \cdot\}} H = \sum_{k=0}^\infty \frac{1}{k!} \mathrm{ad}_F^k(H)$
(Section 4, equation (4.1)). -/
noncomputable def lieExp (F H : FormalSeries n) : FormalSeries n :=
  fun d => ∑ k ∈ Finset.range (totalDeg d + 1),
    (1 / (k.factorial : ℂ)) * MvPowerSeries.coeff d (adIter F k H)
@[simp] theorem coeff_lieExp (F H : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (lieExp F H) = ∑ k ∈ Finset.range (totalDeg d + 1),
      (1 / (k.factorial : ℂ)) * coeff d (adIter F k H) := by rfl
theorem lieExp_add_right (F H₁ H₂ : FormalSeries n) :
    lieExp F (H₁ + H₂) = lieExp F H₁ + lieExp F H₂ := by
  ext d; simp only [coeff_lieExp, map_add, adIter_add_right, mul_add, Finset.sum_add_distrib]
/-- Perturbation sum $\Psi_m$ (Section 4, equation (4.2)). -/
noncomputable def normPsi (Fseq Hseq : ℕ → FormalSeries n) (m : ℕ) : FormalSeries n :=
  ∑ k ∈ Finset.range (m - 2), (1 / (k.factorial : ℂ)) •
    ∑ js ∈ comps 3 (k + 1) (m + 2 * k), nestBracketLast Fseq Hseq js
/-- Quadratic-bracket sum $\Theta_m$ (Section 4, equation (4.2)). -/
noncomputable def normTheta (lam : Fin n → ℂ) (Fseq : ℕ → FormalSeries n) (m : ℕ) :
    FormalSeries n := ∑ k ∈ Finset.Icc 2 (m - 2), (1 / (k.factorial : ℂ)) •
    ∑ js ∈ comps 3 k (m + 2 * k - 2), nestBracket Fseq js (quadHamiltonian lam)
/-- Auxiliary $\hat\Theta_m$ sum (Section 4, equation (4.4)). -/
noncomputable def normThetaHat (Fseq Gseq : ℕ → FormalSeries n) (m : ℕ) : FormalSeries n :=
  -∑ k ∈ Finset.Icc 2 (m - 2), (1 / (k.factorial : ℂ)) •
    ∑ js ∈ comps 3 k (m + 2 * k - 2), nestBracketLast Fseq Gseq js
private theorem nestBracketLast_congr {F₁ F₂ G₁ G₂ : ℕ → FormalSeries n} {js : List ℕ}
    (hF : ∀ a ∈ js.dropLast, F₁ a = F₂ a) (hG : ∀ a ∈ js, G₁ a = G₂ a) :
    nestBracketLast F₁ G₁ js = nestBracketLast F₂ G₂ js := by
  match js with
  | [] => rfl | [j] => exact hG j (by simp)
  | j :: j' :: r =>
    simp only [nestBracketLast]; rw [hF j (by simp), nestBracketLast_congr
      (fun x hx => hF x (by simp [List.dropLast_cons_of_ne_nil, hx]))
      (fun x hx => hG x (List.mem_cons_of_mem j hx))]
private theorem normPsi_congr {F₁ F₂ Hseq : ℕ → FormalSeries n} {m : ℕ}
    (hF : ∀ j < m, F₁ j = F₂ j) : normPsi F₁ Hseq m = normPsi F₂ Hseq m := by
  refine Finset.sum_congr rfl fun k _ => congrArg _ <| Finset.sum_congr rfl fun js hjs => ?_
  rcases (mem_comps_iff 3 (k + 1) (m + 2 * k) js).mp hjs with ⟨hlen, hsum, hmin⟩
  refine nestBracketLast_congr (fun a ha => hF a ?_) (fun _ _ => rfl)
  have := mem_list_add_mul_le_sum hmin (List.mem_of_mem_dropLast ha)
  have : k ≠ 0 := fun hk => by subst hk; rcases js with _ | ⟨_, _ | _⟩ <;> simp at hlen ha
  omega
private theorem normThetaHat_congr {F₁ F₂ G₁ G₂ : ℕ → FormalSeries n} {m : ℕ}
    (hF : ∀ j < m, F₁ j = F₂ j) (hG : ∀ j < m, G₁ j = G₂ j) :
    normThetaHat F₁ G₁ m = normThetaHat F₂ G₂ m := by
  unfold normThetaHat; congr 1
  refine Finset.sum_congr rfl fun k hk => congrArg _ <| Finset.sum_congr rfl fun js hjs => ?_
  have := (Finset.mem_Icc.mp hk).1
  rcases (mem_comps_iff 3 k (m + 2 * k - 2) js).mp hjs with ⟨hlen, hsum, hmin⟩
  exact nestBracketLast_congr (fun a ha => hF a (by
      have := mem_list_add_mul_le_sum hmin (List.mem_of_mem_dropLast ha); omega))
    (fun a ha => hG a (by have := mem_list_add_mul_le_sum hmin ha; omega))
private theorem isHomogeneousDeg_nestBracketLast {Fseq Gseq : ℕ → FormalSeries n}
    (hF : ∀ j, 3 ≤ j → IsHomogeneousDeg j (Fseq j))
    (hG : ∀ j, 3 ≤ j → IsHomogeneousDeg j (Gseq j))
    {js : List ℕ} (hne : js ≠ []) (hjs : ∀ a ∈ js, 3 ≤ a) :
    IsHomogeneousDeg (js.sum + 2 - 2 * js.length) (nestBracketLast Fseq Gseq js) := by
  match js with
  | [] => exact (hne rfl).elim | [j] => simpa [nestBracketLast] using hG j (hjs j (by simp))
  | j :: j' :: r =>
    have hr : ∀ x ∈ j' :: r, 3 ≤ x := fun x hx => hjs x (List.mem_cons_of_mem j hx)
    have hge := list_sum_ge_mul_length hr
    have h := isHomogeneousDeg_poissonBracket (hF j (hjs j (by simp)))
      (isHomogeneousDeg_nestBracketLast hF hG (List.cons_ne_nil j' r) hr)
    rwa [show j + ((j' :: r).sum + 2 - 2 * (j' :: r).length) - 2 =
      (j :: j' :: r).sum + 2 - 2 * (j :: j' :: r).length by
        simp only [List.sum_cons, List.length_cons] at hge ⊢; omega] at h
private theorem homPart_poissonBracket (F G : FormalSeries n) (m : ℕ) :
    homPart m (poissonBracket F G) =
      ∑ a ∈ Finset.Icc 1 (m + 1), poissonBracket (homPart a F) (homPart (m + 2 - a) G) := by
  classical ext d; rw [coeff_homPart, map_sum]; split_ifs with hd
  · have hmul : ∀ v₁ v₂ : PhaseVar n,
        coeff d (MvPowerSeries.pderiv v₁ F * MvPowerSeries.pderiv v₂ G) =
        ∑ a ∈ Finset.Icc 1 (m + 1), coeff d (MvPowerSeries.pderiv v₁ (homPart a F) *
          MvPowerSeries.pderiv v₂ (homPart (m + 2 - a) G)) := fun v₁ v₂ => by
      simp_rw [coeff_mul, MvPowerSeries.coeff_pderiv]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have : totalDeg p.1 + totalDeg p.2 = m := by
        rw [← totalDeg_add, Finset.mem_antidiagonal.mp hp, hd]
      rw [Finset.sum_eq_single (totalDeg p.1 + 1)]
      · simp [coeff_homPart, totalDeg_add, totalDeg_single_one,
          show totalDeg p.2 + 1 = m + 2 - (totalDeg p.1 + 1) by omega]
      · intro a _ hne; simp [coeff_homPart, totalDeg_add, totalDeg_single_one, Ne.symm hne]
      · exact fun hnot => (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
    simp_rw [poissonBracket_def, map_sum, map_sub, pderivY_apply, pderivX_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_sub_distrib, ← hmul, ← hmul]
  · symm; refine Finset.sum_eq_zero fun a ha => ?_
    have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp ha).2
    have hhom := isHomogeneousDeg_poissonBracket
      (isHomogeneousDeg_homPart a F) (isHomogeneousDeg_homPart (m + 2 - a) G)
    rw [show a + (m + 2 - a) - 2 = m by omega] at hhom
    exact (isHomogeneousDeg_iff m _).mp hhom d hd
private theorem homPart_poissonBracket_order {F G : FormalSeries n} (hF : F ∈ HigherOrderSeries n)
    {r : ℕ} (hr : 1 ≤ r) (hG : ∀ e, totalDeg e < r → coeff e G = 0) (m : ℕ) :
    homPart m (poissonBracket F G) = ∑ a ∈ Finset.Icc 3 (m + 2 - r),
      poissonBracket (homPart a F) (homPart (m + 2 - a) G) := by
  rw [homPart_poissonBracket]; symm
  refine Finset.sum_subset (fun _ ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
    fun a ha hnot => ?_
  simp only [Finset.mem_Icc] at ha hnot
  by_cases ha3 : a < 3
  · rw [homPart_eq_zero_of_coeff_zero fun _ _ => mem_higherOrderSeries_iff.mp hF _ (by omega),
      poissonBracket_zero_left]
  · rw [homPart_eq_zero_of_coeff_zero fun _ _ => hG _ (by omega), poissonBracket_zero_right]
private theorem homPart_adIter_hom {F G : FormalSeries n} (hF : F ∈ HigherOrderSeries n)
    {b : ℕ} (hb : 2 ≤ b) (hG : IsHomogeneousDeg b G) (k : ℕ) :
    ∀ m, b ≤ m + 2 * k → homPart m (adIter F k G) =
      ∑ js ∈ comps 3 k (m + 2 * k - b), nestBracket (fun j => homPart j F) js G := by
  induction k with
  | zero =>
    intro m hbm; simp only [adIter_zero, mul_zero, add_zero, comps_zero]; split_ifs with h
    · rw [show m = b by omega]; simp [homPart_eq_self_of_isHomogeneousDeg hG]
    · rw [Finset.sum_empty]; exact homPart_eq_zero_of_isHomogeneousDeg_ne hG (by omega)
  | succ k ih =>
    intro m hbm; rw [adIter_succ, homPart_poissonBracket_order hF (r := b + k) (by omega)
      (fun _ he => coeff_adIter_eq_zero_of_lt hF (r := b)
        (fun _ _ => (isHomogeneousDeg_iff b G).mp hG _ (by omega)) k he), comps, sum_biUnion_cons]
    refine (Finset.sum_congr rfl fun a ha => ?_).trans (sum_Icc_comps_subset le_rfl (by omega)
      fun _ _ _ _ => by omega)
    simp only [Finset.mem_Icc] at ha; rw [ih (m + 2 - a) (by omega), poissonBracket_sum_right,
      show m + 2 - a + 2 * k - b = m + 2 * (k + 1) - b - a by omega]; rfl
private theorem homPart_adIter_higherOrder {F H : FormalSeries n} (hF : F ∈ HigherOrderSeries n)
    (hH : H ∈ HigherOrderSeries n) (k : ℕ) : ∀ m, homPart m (adIter F k H) =
      ∑ js ∈ comps 3 (k + 1) (m + 2 * k),
        nestBracketLast (fun j => homPart j F) (fun j => homPart j H) js := by
  induction k with
  | zero =>
    intro m; simp only [adIter_zero, zero_add, mul_zero, add_zero, comps_one]; split_ifs with hm
    · simp [nestBracketLast]
    · rw [Finset.sum_empty]
      exact homPart_eq_zero_of_coeff_zero fun _ _ => mem_higherOrderSeries_iff.mp hH _ (by omega)
  | succ k ih =>
    intro m; rw [adIter_succ, homPart_poissonBracket_order hF (r := 3 + k) (by omega)
      (fun _ he => coeff_adIter_eq_zero_of_lt hF (mem_higherOrderSeries_iff.mp hH) k he),
      comps, sum_biUnion_cons]
    refine (Finset.sum_congr rfl fun a ha => ?_).trans (sum_Icc_comps_subset le_rfl (by omega)
      fun _ _ _ _ => by omega)
    simp only [Finset.mem_Icc] at ha; rw [ih (m + 2 - a), poissonBracket_sum_right,
      show m + 2 - a + 2 * k = m + 2 * (k + 1) - a by omega]
    refine Finset.sum_congr rfl fun rest hrest => ?_
    have hlen := ((mem_comps_iff 3 (k + 1) _ rest).mp hrest).1
    cases rest with | nil => simp at hlen | cons _ _ => rfl
private theorem homPart_lieExp_eq_sum (F H : FormalSeries n) (m : ℕ) :
    homPart m (lieExp F H) =
      ∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℂ)) • homPart m (adIter F k H) := by
  ext d; rw [coeff_homPart, map_sum]; split_ifs with hd
  · rw [coeff_lieExp, hd]; exact Finset.sum_congr rfl fun _ _ => by
      rw [map_smul, smul_eq_mul, coeff_homPart, ite_eq_left_iff.mpr fun h => (h hd).elim]
  · symm; exact Finset.sum_eq_zero fun _ _ => by
      rw [map_smul, smul_eq_mul, coeff_homPart, ite_eq_right_iff.mpr fun h => (hd h).elim, mul_zero]
private theorem homPart_adIter_quad_eq_zero {F : FormalSeries n} (hF : F ∈ HigherOrderSeries n)
    (lam : Fin n → ℂ) {m k : ℕ} (h : m < 2 + k) :
    homPart m (adIter F k (quadHamiltonian lam)) = 0 :=
  homPart_eq_zero_of_coeff_zero fun _ _ => coeff_adIter_eq_zero_of_lt hF (r := 2)
    (fun _ _ => (isHomogeneousDeg_iff 2 _).mp (isHomogeneousDeg_quadHamiltonian lam) _ (by omega))
    k (by omega)
theorem homPart_lieExp_lt_three (lam : Fin n → ℂ) {F H : FormalSeries n}
    (hF : F ∈ HigherOrderSeries n) (hH : H ∈ HigherOrderSeries n) {m : ℕ} (hm : m < 3) :
    homPart m (lieExp F (quadHamiltonian lam + H)) =
      if m = 2 then quadHamiltonian lam else 0 := by
  rw [lieExp_add_right, map_add, homPart_lieExp_eq_sum, homPart_lieExp_eq_sum,
    show ∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℂ)) • homPart m (adIter F k H) = 0 from
      Finset.sum_eq_zero fun k _ => by rw [homPart_eq_zero_of_coeff_zero fun _ _ =>
        coeff_adIter_eq_zero_of_lt hF (mem_higherOrderSeries_iff.mp hH) k (by omega), smul_zero],
    add_zero, Finset.sum_eq_single 0]
  · simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_smul, adIter_zero]; split_ifs with h2
    · subst h2; exact homPart_eq_self_of_isHomogeneousDeg (isHomogeneousDeg_quadHamiltonian lam)
    · exact homPart_eq_zero_of_isHomogeneousDeg_ne (isHomogeneousDeg_quadHamiltonian lam) h2
  · exact fun k _ hk => by rw [homPart_adIter_quad_eq_zero hF lam (by omega), smul_zero]
  · exact fun h0 => (h0 (Finset.mem_range.mpr (Nat.succ_pos m))).elim
/-- **Homogeneous Expansion of $e^{\{F, \cdot\}}(H_2 + H_*)$** (Section 4, equation (4.2)): for
$F, H_* \in \mathcal{F}$ and $m \ge 3$,
$(e^{\{F, \cdot\}}(H_2 + H_*))_m = \{F_m, H_2\} + \Psi_m + \Theta_m$. -/
theorem homPart_lieExp_eq (lam : Fin n → ℂ) {F H : FormalSeries n}
    (hF : F ∈ HigherOrderSeries n) (hH : H ∈ HigherOrderSeries n) {m : ℕ} (hm : 3 ≤ m) :
    homPart m (lieExp F (quadHamiltonian lam + H)) =
      poissonBracket (homPart m F) (quadHamiltonian lam) +
        normPsi (fun j => homPart j F) (fun j => homPart j H) m +
        normTheta lam (fun j => homPart j F) m := by
  rw [lieExp_add_right, map_add, homPart_lieExp_eq_sum, homPart_lieExp_eq_sum]
  have hQ : ∑ k ∈ Finset.range (m + 1),
        (1 / (k.factorial : ℂ)) • homPart m (adIter F k (quadHamiltonian lam)) =
      poissonBracket (homPart m F) (quadHamiltonian lam) +
        normTheta lam (fun j => homPart j F) m := by
    refine (Finset.sum_subset (s₁ := Finset.Icc 1 (m - 2)) (fun _ hk => by
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega) fun k hk hnot => ?_).symm.trans
      ?_
    · simp only [Finset.mem_range, Finset.mem_Icc] at hk hnot
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [adIter_zero, homPart_eq_zero_of_isHomogeneousDeg_ne
          (isHomogeneousDeg_quadHamiltonian lam) (by omega), smul_zero]
      · rw [homPart_adIter_quad_eq_zero hF lam (by omega), smul_zero]
    · rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ m - 2),
        Finset.sum_insert (by simp)]
      congr 1
      · rw [homPart_adIter_hom hF le_rfl (isHomogeneousDeg_quadHamiltonian lam) 1 m (by omega)]
        simp [comps_one, hm]
      · exact Finset.sum_congr rfl fun k _ => by
          rw [homPart_adIter_hom hF le_rfl (isHomogeneousDeg_quadHamiltonian lam) k m (by omega)]
  have hP : ∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℂ)) • homPart m (adIter F k H) =
      normPsi (fun j => homPart j F) (fun j => homPart j H) m := by
    refine (Finset.sum_subset (s₁ := Finset.range (m - 2))
        (fun _ hk => by simp only [Finset.mem_range] at hk ⊢; omega) fun k hk hnot => ?_).symm.trans
      (Finset.sum_congr rfl fun k _ => by rw [homPart_adIter_higherOrder hF hH k m])
    simp only [Finset.mem_range] at hk hnot; rw [homPart_eq_zero_of_coeff_zero fun _ _ =>
      coeff_adIter_eq_zero_of_lt hF (mem_higherOrderSeries_iff.mp hH) k (by omega), smul_zero]
  rw [hQ, hP]; abel

/-! ## 3. Genuine Birkhoff Normalization (`PhiTrue`, `FNorm`, `NNorm`, Section 4 eq. (4.3)) -/
private theorem nestBracket_eq_nestBracketLast_neg (Fseq Gseq : ℕ → FormalSeries n)
    (H₂ : FormalSeries n) (hG : ∀ j, poissonBracket (Fseq j) H₂ = -Gseq j)
    {js : List ℕ} (hjs : js ≠ []) : nestBracket Fseq js H₂ = -nestBracketLast Fseq Gseq js := by
  match js with
  | [] => exact (hjs rfl).elim | [j] => exact hG j
  | j :: j' :: r =>
    rw [nestBracket_cons, nestBracketLast,
      nestBracket_eq_nestBracketLast_neg Fseq Gseq H₂ hG (List.cons_ne_nil j' r),
      poissonBracket_neg_right]
/-- Generalized recursion `PhiGen lam L H m`: gives `PhiTrue` for $L = I - \mathcal{A}$. -/
noncomputable def PhiGen (lam : Fin n → ℂ) (L : FormalSeries n →ₗ[ℂ] FormalSeries n)
    (H : FormalSeries n) : ℕ → FormalSeries n
  | m => if m < 3 then 0 else
      let prev := fun j => if j < m then PhiGen lam L H j else 0
      normPsi (fun j => opB lam (prev j)) (fun j => homPart j H) m +
        normThetaHat (fun j => opB lam (prev j)) (fun j => L (prev j)) m
termination_by m => m
/-- Genuine degree-$m$ RHS $\Phi_m^{\mathrm{true}} = \Psi_m + \Theta_m$ (eqs. (4.2)–(4.3)). -/
noncomputable def PhiTrue (lam : Fin n → ℂ) (H : FormalSeries n) (m : ℕ) : FormalSeries n :=
  PhiGen lam (LinearMap.id - opA lam) H m
/-- Degree-$m$ generating Hamiltonian $F_m = \mathcal{B} \Phi_m^{\mathrm{true}}$ (eq. (4.3)). -/
noncomputable def FNorm (lam : Fin n → ℂ) (H : FormalSeries n) (m : ℕ) : FormalSeries n :=
  opB lam (PhiTrue lam H m)
/-- Degree-$m$ Birkhoff normal form term $N_m = \mathcal{A} \Phi_m^{\mathrm{true}}$ (eq. (4.3)). -/
noncomputable def NNorm (lam : Fin n → ℂ) (H : FormalSeries n) (m : ℕ) : FormalSeries n :=
  opA lam (PhiTrue lam H m)
theorem PhiGen_of_lt_three (lam : Fin n → ℂ) (L : FormalSeries n →ₗ[ℂ] FormalSeries n)
    (H : FormalSeries n) {m : ℕ} (hm : m < 3) : PhiGen lam L H m = 0 := by
  rw [PhiGen, ite_eq_left_iff.mpr fun h => (h hm).elim]
theorem PhiGen_eq_of_ge_three (lam : Fin n → ℂ) (L : FormalSeries n →ₗ[ℂ] FormalSeries n)
    (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    PhiGen lam L H m =
      normPsi (fun j => opB lam (PhiGen lam L H j)) (fun j => homPart j H) m +
        normThetaHat (fun j => opB lam (PhiGen lam L H j)) (fun j => L (PhiGen lam L H j)) m := by
  rw [PhiGen, ite_eq_right_iff.mpr fun h => by omega]; dsimp only
  rw [normPsi_congr (fun j hj => by rw [ite_eq_left_iff.mpr (by omega)]),
    normThetaHat_congr (fun j hj => by rw [ite_eq_left_iff.mpr (by omega)])
      (fun j hj => by rw [ite_eq_left_iff.mpr (by omega)])]
theorem PhiTrue_of_lt_three (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : m < 3) :
    PhiTrue lam H m = 0 := PhiGen_of_lt_three lam _ H hm
theorem FNorm_of_lt_three (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : m < 3) :
    FNorm lam H m = 0 := by rw [FNorm, PhiTrue_of_lt_three lam H hm, map_zero]
theorem NNorm_of_lt_three (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : m < 3) :
    NNorm lam H m = 0 := by rw [NNorm, PhiTrue_of_lt_three lam H hm, map_zero]
/-- Exact homological bracket identity: $\{F_j, H_2\} = -(\Phi_j^{\mathrm{true}} - N_j)$. -/
theorem poissonBracket_FNorm_quadHamiltonian (lam : Fin n → ℂ) (H : FormalSeries n) (j : ℕ) :
    poissonBracket (FNorm lam H j) (quadHamiltonian lam) = -(PhiTrue lam H j - NNorm lam H j) := by
  rw [poissonBracket_quadHamiltonian_right, FNorm, opD_opB, NNorm]
theorem PhiTrue_eq_of_ge_three (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    PhiTrue lam H m =
      normPsi (FNorm lam H) (fun j => homPart j H) m + normTheta lam (FNorm lam H) m := by
  rw [PhiTrue, PhiGen_eq_of_ge_three lam _ H hm]; congr 1
  unfold normTheta normThetaHat; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_; have := (Finset.mem_Icc.mp hk).1
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun js hjs => ?_)
  have hlen := ((mem_comps_iff 3 k (m + 2 * k - 2) js).mp hjs).1
  rw [nestBracket_eq_nestBracketLast_neg (FNorm lam H) (fun j => PhiTrue lam H j - NNorm lam H j)
    (quadHamiltonian lam) (poissonBracket_FNorm_quadHamiltonian lam H)
    (fun h => by simp [h] at hlen; omega)]; rfl
private theorem nestBracketLast_neg_right (Fseq Gseq : ℕ → FormalSeries n) (js : List ℕ) :
    nestBracketLast Fseq (fun j => -Gseq j) js = -nestBracketLast Fseq Gseq js := by
  match js with
  | [] => simp [nestBracketLast]
  | [j] => rfl
  | j :: j' :: r =>
    simp only [nestBracketLast, nestBracketLast_neg_right Fseq Gseq (j' :: r),
      poissonBracket_neg_right]
/-- Recursive equation (4.4) (`\label{Phi}`, Section 4) for $\Phi_m = \hat\Psi_m + \hat\Theta_m$
written with `+` and $(\mathcal{A} - I)$ in the rightmost slot of $\hat\Theta_m$. -/
theorem PhiTrue_eq_eq4_4 (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    PhiTrue lam H m =
      normPsi (fun j => opB lam (PhiTrue lam H j)) (fun j => homPart j H) m +
        ∑ k ∈ Finset.Icc 2 (m - 2), (1 / (k.factorial : ℂ)) •
          ∑ js ∈ comps 3 k (m + 2 * k - 2),
            nestBracketLast (fun j => opB lam (PhiTrue lam H j))
              (fun j =>
                (opA lam - (LinearMap.id : FormalSeries n →ₗ[ℂ] FormalSeries n))
                  (PhiTrue lam H j)) js := by
  rw [PhiTrue, PhiGen_eq_of_ge_three lam _ H hm]; congr 1
  unfold normThetaHat; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun js _ => ?_)
  rw [← nestBracketLast_neg_right]
  refine nestBracketLast_congr (fun _ _ => rfl) fun j _ => ?_
  simp only [LinearMap.sub_apply, LinearMap.id_apply, neg_sub]; rfl
theorem PhiTrue_three (lam : Fin n → ℂ) (H : FormalSeries n) : PhiTrue lam H 3 = homPart 3 H := by
  rw [PhiTrue_eq_of_ge_three lam H le_rfl]; simp [normPsi, normTheta, comps_one, nestBracketLast]
theorem isHomogeneousDeg_PhiTrue (lam : Fin n → ℂ) (H : FormalSeries n) (m : ℕ) :
    IsHomogeneousDeg m (PhiTrue lam H m) := by
  induction m using Nat.strong_induction_on with | ind m ih =>
    by_cases hm : m < 3
    · rw [PhiTrue_of_lt_three lam H hm]; exact isHomogeneousDeg_zero m
    · rw [PhiTrue, PhiGen_eq_of_ge_three lam _ H (by omega)]
      let Fp a := if a < m then FNorm lam H a else 0
      let Gp a := if a < m then PhiTrue lam H a - NNorm lam H a else 0
      have hFp : ∀ a, 3 ≤ a → IsHomogeneousDeg a (Fp a) := fun a _ => by
        dsimp only [Fp]; split_ifs with h <;>
          [exact isHomogeneousDeg_opB lam (ih a h); exact isHomogeneousDeg_zero a]
      have hGp : ∀ a, 3 ≤ a → IsHomogeneousDeg a (Gp a) := fun a _ => by
        dsimp only [Gp]; split_ifs with h
        · rw [sub_eq_add_neg, ← neg_one_smul ℂ]
          exact isHomogeneousDeg_add (ih a h)
            (isHomogeneousDeg_smul _ (isHomogeneousDeg_opA lam (ih a h)))
        · exact isHomogeneousDeg_zero a
      have hsum : ∀ {k T : ℕ} {G : ℕ → FormalSeries n}, 1 ≤ k → T = m + 2 * k - 2 →
          (∀ j, 3 ≤ j → IsHomogeneousDeg j (G j)) →
          IsHomogeneousDeg m (∑ js ∈ comps 3 k T, nestBracketLast Fp G js) :=
        fun {k T _} hk hT hG => isHomogeneousDeg_sum _ _ _ fun js hjs => by
          rcases (mem_comps_iff 3 k T js).mp hjs with ⟨hlen, hsum, hmin⟩
          have h := isHomogeneousDeg_nestBracketLast hFp hG
            (fun h => by simp [h] at hlen; omega) hmin
          rwa [show js.sum + 2 - 2 * js.length = m by omega] at h
      rw [← normPsi_congr (F₁ := Fp) (fun j hj => by simp [Fp, FNorm, PhiTrue, hj]),
        ← normThetaHat_congr (F₁ := Fp) (G₁ := Gp) (fun j hj => by simp [Fp, FNorm, PhiTrue, hj])
          (fun j hj => by simp [Gp, NNorm, PhiTrue, hj]), normThetaHat, ← neg_one_smul ℂ]
      exact isHomogeneousDeg_add
        (isHomogeneousDeg_sum _ _ _ fun k _ => isHomogeneousDeg_smul _ <|
          hsum (by omega) (by omega) fun j _ => isHomogeneousDeg_homPart j H)
        (isHomogeneousDeg_smul _ <| isHomogeneousDeg_sum _ _ _ fun k hk =>
          isHomogeneousDeg_smul _ <| hsum (by have := (Finset.mem_Icc.mp hk).1; omega) rfl hGp)
theorem isHomogeneousDeg_FNorm (lam : Fin n → ℂ) (H : FormalSeries n) (m : ℕ) :
    IsHomogeneousDeg m (FNorm lam H m) :=
  isHomogeneousDeg_opB lam (isHomogeneousDeg_PhiTrue lam H m)
theorem isHomogeneousDeg_NNorm (lam : Fin n → ℂ) (H : FormalSeries n) (m : ℕ) :
    IsHomogeneousDeg m (NNorm lam H m) :=
  isHomogeneousDeg_opA lam (isHomogeneousDeg_PhiTrue lam H m)
/-- Assembled Birkhoff normalizing generator $F = \sum_{m \ge 3} F_m \in \mathcal{F}$. -/
noncomputable def FNormSeries (lam : Fin n → ℂ) (H : FormalSeries n) : FormalSeries n :=
  fun d => coeff d (FNorm lam H (totalDeg d))
/-- Assembled Birkhoff normal form perturbation $N_* = \sum_{m \ge 3} N_m \in \mathcal{F}$. -/
noncomputable def NNormSeries (lam : Fin n → ℂ) (H : FormalSeries n) : FormalSeries n :=
  fun d => coeff d (NNorm lam H (totalDeg d))
@[simp] theorem coeff_FNormSeries (lam : Fin n → ℂ) (H : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (FNormSeries lam H) = coeff d (FNorm lam H (totalDeg d)) := by rfl
@[simp] theorem coeff_NNormSeries (lam : Fin n → ℂ) (H : FormalSeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (NNormSeries lam H) = coeff d (NNorm lam H (totalDeg d)) := by rfl
private theorem homPart_mk_hom {F : FormalSeries n} {S : ℕ → FormalSeries n}
    (hF : ∀ d, coeff d F = coeff d (S (totalDeg d))) (hS : ∀ k, IsHomogeneousDeg k (S k)) (m : ℕ) :
    homPart m F = S m := by
  ext d; rw [coeff_homPart]
  split_ifs with h <;> [rw [hF, h]; exact ((isHomogeneousDeg_iff m _).mp (hS m) d h).symm]
theorem homPart_FNormSeries (lam : Fin n → ℂ) (H : FormalSeries n) (m : ℕ) :
    homPart m (FNormSeries lam H) = FNorm lam H m :=
  homPart_mk_hom (coeff_FNormSeries lam H) (isHomogeneousDeg_FNorm lam H) m
theorem homPart_NNormSeries (lam : Fin n → ℂ) (H : FormalSeries n) (m : ℕ) :
    homPart m (NNormSeries lam H) = NNorm lam H m :=
  homPart_mk_hom (coeff_NNormSeries lam H) (isHomogeneousDeg_NNorm lam H) m
/-- **Genuine Birkhoff Normalization Theorem** (Section 4, equations (4.1)–(4.3)): for any
$H_* \in \mathcal{F}$, $F, N_* \in \mathcal{F}$, $\mathcal{D} N_* = 0$, and
$e^{\{F, \cdot\}}(H_2 + H_*) = H_2 + N_*$. -/
theorem birkhoff_normalization_eq (lam : Fin n → ℂ) {H : FormalSeries n}
    (hH : H ∈ HigherOrderSeries n) :
    FNormSeries lam H ∈ HigherOrderSeries n ∧ NNormSeries lam H ∈ HigherOrderSeries n ∧
      opD lam (NNormSeries lam H) = 0 ∧
      lieExp (FNormSeries lam H) (quadHamiltonian lam + H) =
        quadHamiltonian lam + NNormSeries lam H := by
  have hF_mem : FNormSeries lam H ∈ HigherOrderSeries n := mem_higherOrderSeries_iff.mpr fun _ hd =>
    by rw [coeff_FNormSeries, FNorm_of_lt_three lam H hd, map_zero]
  have hN_mem : NNormSeries lam H ∈ HigherOrderSeries n := mem_higherOrderSeries_iff.mpr fun _ hd =>
    by rw [coeff_NNormSeries, NNorm_of_lt_three lam H hd, map_zero]
  refine ⟨hF_mem, hN_mem, (by
    ext d; rw [coeff_opD, coeff_NNormSeries, map_zero, NNorm, coeff_opA]
    split_ifs with h <;> simp [h]), ?_⟩
  ext d; suffices homPart (totalDeg d) (lieExp (FNormSeries lam H) (quadHamiltonian lam + H)) =
      homPart (totalDeg d) (quadHamiltonian lam + NNormSeries lam H) by
    simpa [coeff_homPart] using congrArg (coeff d) this
  by_cases hm : totalDeg d < 3
  · rw [homPart_lieExp_lt_three lam hF_mem hH hm, map_add, homPart_NNormSeries,
      NNorm_of_lt_three lam H hm, add_zero]
    split_ifs with h2
    · rw [h2]; exact (homPart_eq_self_of_isHomogeneousDeg
        (isHomogeneousDeg_quadHamiltonian lam)).symm
    · exact (homPart_eq_zero_of_isHomogeneousDeg_ne (isHomogeneousDeg_quadHamiltonian lam) h2).symm
  · have hge : 3 ≤ totalDeg d := by omega
    rw [homPart_lieExp_eq lam hF_mem hH hge, map_add,
      homPart_eq_zero_of_isHomogeneousDeg_ne (isHomogeneousDeg_quadHamiltonian lam) (by omega),
      zero_add, homPart_NNormSeries, show (fun j => homPart j (FNormSeries lam H)) = FNorm lam H
        from funext (homPart_FNormSeries lam H),
      homPart_FNormSeries, poissonBracket_FNorm_quadHamiltonian, add_assoc,
      ← PhiTrue_eq_of_ge_three lam H hge]; abel

/-! ## 4. Homogeneous Evaluation (`homEval`), `opLambdaTrue`, and Lemma 5.1 -/

/-- Nested $\mathcal{B}$-brackets of operators `P` along `cs` with rightmost operator `Q`. -/
noncomputable def nestOpBLast (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n) :
    List ℕ → (ℕ → FormalSeries n) → FormalSeries n
  | [], _ => 0 | [c], G => Q c G
  | c :: c' :: cs, G =>
    poissonBracket (opB lam (P c G)) (nestOpBLast lam P Q (c' :: cs) (fun i => G (i + c)))
theorem nestOpBLast_neg_right (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n) (cs : List ℕ) (G : ℕ → FormalSeries n) :
    nestOpBLast lam P (fun c G' => -Q c G') cs G = -nestOpBLast lam P Q cs G := by
  match cs with
  | [] => simp [nestOpBLast]
  | [c] => rfl
  | c :: c' :: r =>
    simp only [nestOpBLast, nestOpBLast_neg_right lam P Q (c' :: r), poissonBracket_neg_right]
theorem nestOpBLast_sub_right (lam : Fin n → ℂ)
    (P Q₁ Q₂ : ℕ → (ℕ → FormalSeries n) → FormalSeries n)
    (cs : List ℕ) (G : ℕ → FormalSeries n) :
    nestOpBLast lam P (fun c G' => Q₁ c G' - Q₂ c G') cs G =
      nestOpBLast lam P Q₁ cs G - nestOpBLast lam P Q₂ cs G := by
  match cs with
  | [] => simp [nestOpBLast]
  | [c] => rfl
  | c :: c' :: r =>
    simp only [nestOpBLast, nestOpBLast_sub_right lam P Q₁ Q₂ (c' :: r), poissonBracket_sub_right]
private theorem nestOpBLast_append_eq_zero (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n) (cs : List ℕ) {cl : ℕ}
    (hQ : ∀ G', Q cl G' = 0) (G : ℕ → FormalSeries n) :
    nestOpBLast lam P Q (cs ++ [cl]) G = 0 := by
  induction cs generalizing G with | nil => exact hQ G | cons c r ih =>
    rcases List.exists_cons_of_ne_nil (by simp : r ++ [cl] ≠ []) with ⟨c', r', hrc⟩
    change nestOpBLast lam P Q (c :: (r ++ [cl])) G = 0
    rw [hrc, nestOpBLast, ← hrc, ih, poissonBracket_zero_right]
private theorem nestOpBLast_congr (lam : Fin n → ℂ)
    {P₁ P₂ Q₁ Q₂ : ℕ → (ℕ → FormalSeries n) → FormalSeries n} {cs : List ℕ}
    {G : ℕ → FormalSeries n} (hP : ∀ c ∈ cs.dropLast, ∀ G', P₁ c G' = P₂ c G')
    (hQ : ∀ h : cs ≠ [], ∀ G', Q₁ (cs.getLast h) G' = Q₂ (cs.getLast h) G') :
    nestOpBLast lam P₁ Q₁ cs G = nestOpBLast lam P₂ Q₂ cs G := by
  match cs with
  | [] => rfl | [c] => exact hQ (by simp) G
  | c :: c' :: r =>
    simp only [nestOpBLast, hP c (by simp)]
    rw [nestOpBLast_congr lam (fun x hx => hP x (by simp [List.dropLast_cons_of_ne_nil, hx]))
      (fun _ G' => by simpa [List.getLast_cons (List.cons_ne_nil c' r)] using hQ (by simp) G')]
private theorem nestOpBLast_arg_congr (lam : Fin n → ℂ)
    {P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n} {cs : List ℕ}
    (hP : ∀ c ∈ cs.dropLast, ∀ G₁ G₂, (∀ i < c, G₁ i = G₂ i) → P c G₁ = P c G₂)
    (hQ : ∀ h : cs ≠ [], ∀ G₁ G₂, (∀ i < cs.getLast h, G₁ i = G₂ i) →
      Q (cs.getLast h) G₁ = Q (cs.getLast h) G₂)
    {G₁ G₂ : ℕ → FormalSeries n} (hG : ∀ i < cs.sum, G₁ i = G₂ i) :
    nestOpBLast lam P Q cs G₁ = nestOpBLast lam P Q cs G₂ := by
  match cs with
  | [] => rfl | [c] => exact hQ (by simp) G₁ G₂ (fun i hi => hG i (by simpa using hi))
  | c :: c' :: r =>
    simp only [nestOpBLast]
    rw [hP c (by simp) G₁ G₂ (fun i hi => hG i (by simp only [List.sum_cons]; omega)),
      nestOpBLast_arg_congr lam (fun x hx => hP x (by simp [List.dropLast_cons_of_ne_nil, hx]))
        (fun _ => by simpa [List.getLast_cons (List.cons_ne_nil c' r)] using hQ (by simp))
        (fun i hi => hG (i + c) (by simp only [List.sum_cons] at hi ⊢; omega))]
/-- Generalized recursive $s$-linear operator $\Lambda_s^{(L)}$ (eq. (5.3)). -/
noncomputable def opLambdaGen (lam : Fin n → ℂ) (L : FormalSeries n →ₗ[ℂ] FormalSeries n) :
    ℕ → (ℕ → FormalSeries n) → FormalSeries n
  | 0, _ => 0 | 1, G => G 0
  | s + 2, G =>
    let prev := fun k G' => if k < s + 2 then opLambdaGen lam L k G' else 0
    (∑ r ∈ Finset.Icc 1 (s + 1), (1 / (r.factorial : ℂ)) •
        ∑ cs ∈ comps 1 r (s + 1), nestOpBLast lam prev (fun _ G' => G' 0) (cs ++ [1]) G) -
      ∑ r ∈ Finset.Icc 2 (s + 2), (1 / (r.factorial : ℂ)) •
        ∑ cs ∈ comps 1 r (s + 2), nestOpBLast lam prev (fun k G' => L (prev k G')) cs G
termination_by s => s
/-- Genuine Birkhoff $s$-linear operator $\Lambda_s^{\mathrm{true}}$ using $(I - \mathcal{A})$ in
the rightmost slot of the negative sum. -/
noncomputable def opLambdaTrue (lam : Fin n → ℂ) (s : ℕ) (G : ℕ → FormalSeries n) :
    FormalSeries n := opLambdaGen lam (LinearMap.id - opA lam) s G
theorem opLambdaGen_zero (lam : Fin n → ℂ) (L : FormalSeries n →ₗ[ℂ] FormalSeries n)
    (G : ℕ → FormalSeries n) : opLambdaGen lam L 0 G = 0 := by rw [opLambdaGen]
theorem opLambdaGen_one (lam : Fin n → ℂ) (L : FormalSeries n →ₗ[ℂ] FormalSeries n)
    (G : ℕ → FormalSeries n) : opLambdaGen lam L 1 G = G 0 := by rw [opLambdaGen]
theorem opLambdaGen_succ_succ (lam : Fin n → ℂ) (L : FormalSeries n →ₗ[ℂ] FormalSeries n)
    (s : ℕ) (G : ℕ → FormalSeries n) :
    opLambdaGen lam L (s + 2) G =
      (∑ r ∈ Finset.Icc 1 (s + 1), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 1),
          nestOpBLast lam (opLambdaGen lam L) (fun _ G' => G' 0) (cs ++ [1]) G) -
        ∑ r ∈ Finset.Icc 2 (s + 2), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 2),
          nestOpBLast lam (opLambdaGen lam L) (fun k G' => L (opLambdaGen lam L k G')) cs G := by
  rw [opLambdaGen]; dsimp only; congr 1
  · refine Finset.sum_congr rfl fun r _ => congrArg _ <| Finset.sum_congr rfl fun cs hcs => ?_
    rcases (mem_comps_iff 1 r (s + 1) cs).mp hcs with ⟨_, hsum, hmin⟩
    exact nestOpBLast_congr lam (fun c hc _ => by
      rw [List.dropLast_concat] at hc
      have := mem_list_add_mul_le_sum hmin hc; rw [ite_eq_left_iff.mpr (by omega)]) (fun _ _ => rfl)
  · refine Finset.sum_congr rfl fun r hr => congrArg _ <| Finset.sum_congr rfl fun cs hcs => ?_
    have := (Finset.mem_Icc.mp hr).1
    rcases (mem_comps_iff 1 r (s + 2) cs).mp hcs with ⟨hlen, hsum, hmin⟩
    exact nestOpBLast_congr lam
      (fun c hc _ => by have := mem_list_add_mul_le_sum hmin (List.mem_of_mem_dropLast hc)
                        rw [ite_eq_left_iff.mpr (by omega)])
      (fun h _ => by have := mem_list_add_mul_le_sum hmin (List.getLast_mem h)
                     rw [ite_eq_left_iff.mpr (by omega)])
/-- Base case $\Lambda_1(G_0) = G_0$ (eq. (5.3), Section 5). -/
theorem opLambdaTrue_one (lam : Fin n → ℂ) (G : ℕ → FormalSeries n) :
    opLambdaTrue lam 1 G = G 0 :=
  opLambdaGen_one lam (LinearMap.id - opA lam) G
/-- Explicit equation (5.3) (`\label{Lambda}`, Section 5) for $\Lambda_{s+2}$ written with `+`
and $(\mathcal{A} - I)$ in the rightmost slot of the second sum. -/
theorem opLambdaTrue_succ_succ_add (lam : Fin n → ℂ) (s : ℕ) (G : ℕ → FormalSeries n) :
    opLambdaTrue lam (s + 2) G =
      (∑ r ∈ Finset.Icc 1 (s + 1), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 1),
          nestOpBLast lam (opLambdaTrue lam) (fun _ G' => G' 0) (cs ++ [1]) G) +
        ∑ r ∈ Finset.Icc 2 (s + 2), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 2),
          nestOpBLast lam (opLambdaTrue lam)
            (fun k G' =>
              (opA lam - (LinearMap.id : FormalSeries n →ₗ[ℂ] FormalSeries n))
                (opLambdaTrue lam k G')) cs G := by
  rw [opLambdaTrue, opLambdaGen_succ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun cs _ => ?_)
  rw [← nestOpBLast_neg_right]
  refine nestOpBLast_congr lam (fun _ _ _ => rfl) fun _ _ => ?_
  simp only [LinearMap.sub_apply, LinearMap.id_apply, neg_sub]; rfl
private theorem opLambdaGen_arg_congr (lam : Fin n → ℂ)
    (L : FormalSeries n →ₗ[ℂ] FormalSeries n) (s : ℕ) {G₁ G₂ : ℕ → FormalSeries n}
    (hG : ∀ i < s, G₁ i = G₂ i) : opLambdaGen lam L s G₁ = opLambdaGen lam L s G₂ := by
  induction s using Nat.strong_induction_on generalizing G₁ G₂ with | ind s ih =>
    rcases s with _ | _ | s
    · rw [opLambdaGen_zero, opLambdaGen_zero]
    · rw [opLambdaGen_one, opLambdaGen_one]; exact hG 0 (by omega)
    · rw [opLambdaGen_succ_succ, opLambdaGen_succ_succ]; congr 1
      · refine Finset.sum_congr rfl fun r _ => congrArg _ <| Finset.sum_congr rfl fun cs hcs => ?_
        rcases (mem_comps_iff 1 r (s + 1) cs).mp hcs with ⟨_, hsum, hmin⟩
        exact nestOpBLast_arg_congr lam (fun c hc _ _ h => by
          rw [List.dropLast_concat] at hc
          exact ih c (by have := mem_list_add_mul_le_sum hmin hc; omega) h)
          (fun _ _ _ h => h 0 (by simp))
          (fun i hi => hG i (by simp only [List.sum_append, List.sum_singleton] at hi; omega))
      · refine Finset.sum_congr rfl fun r hr => congrArg _ <| Finset.sum_congr rfl fun cs hcs => ?_
        have := (Finset.mem_Icc.mp hr).1
        rcases (mem_comps_iff 1 r (s + 2) cs).mp hcs with ⟨hlen, hsum, hmin⟩
        exact nestOpBLast_arg_congr lam (fun c hc _ _ h => ih c (by
            have := mem_list_add_mul_le_sum hmin (List.mem_of_mem_dropLast hc); omega) h)
          (fun h _ _ h' => congrArg L (ih _ (by
            have := mem_list_add_mul_le_sum hmin (List.getLast_mem h); omega) h'))
          (fun i hi => hG i (by omega))
/-- Homogeneous evaluation $P_s^k = \sum_{j_1 + \cdots + j_s = k,\; j_i \ge 3}
P_s(H_{j_1}, \ldots, H_{j_s})$ (Section 5, page 13). -/
noncomputable def homEval (P : (ℕ → FormalSeries n) → FormalSeries n)
    (H : FormalSeries n) (s k : ℕ) : FormalSeries n :=
  ∑ js ∈ comps 3 s k, P (fun i => homPart (js.getD i 0) H)
private theorem homEval_eq_zero_of_lt (P : (ℕ → FormalSeries n) → FormalSeries n)
    (H : FormalSeries n) {s k : ℕ} (h : k < 3 * s) : homEval P H s k = 0 := by
  rw [homEval, comps_eq_empty_of_lt (by omega), Finset.sum_empty]
/-- Equation (5.1) (`\label{PR}`, Section 5):
$\{P_{s_1}, R_{s_2}\}^k = \sum_{k_1 + k_2 = k} \{P_{s_1}^{k_1}, R_{s_2}^{k_2}\}$. -/
theorem homEval_poissonBracket {P₁ P₂ : (ℕ → FormalSeries n) → FormalSeries n} {s₁ s₂ : ℕ}
    (hP₁ : ∀ G₁ G₂, (∀ i < s₁, G₁ i = G₂ i) → P₁ G₁ = P₁ G₂)
    (hP₂ : ∀ G₁ G₂, (∀ i < s₂, G₁ i = G₂ i) → P₂ G₁ = P₂ G₂)
    (H : FormalSeries n) (k : ℕ) :
    homEval (fun G => poissonBracket (P₁ G) (P₂ (fun i => G (i + s₁)))) H (s₁ + s₂) k =
      ∑ k₁ ∈ Finset.Icc 0 k, poissonBracket (homEval P₁ H s₁ k₁) (homEval P₂ H s₂ (k - k₁)) := by
  unfold homEval; rw [sum_comps_add]
  refine Finset.sum_congr rfl fun k₁ _ => ?_; rw [poissonBracket_sum_left]
  refine Finset.sum_congr rfl fun l₁ hl₁ => ?_
  have hl₁_len := ((mem_comps_iff 3 s₁ k₁ l₁).mp hl₁).1; rw [poissonBracket_sum_right]
  refine Finset.sum_congr rfl fun _ _ => congrArg₂ poissonBracket
    (hP₁ _ _ fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < l₁.length)])
    (hP₂ _ _ fun i _ => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : l₁.length ≤ i + s₁),
        hl₁_len])
private theorem sum_comps_nestBracketLast_homEval (lam : Fin n → ℂ)
    {P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n}
    (hP : ∀ c, 1 ≤ c → ∀ G₁ G₂, (∀ i < c, G₁ i = G₂ i) → P c G₁ = P c G₂)
    (hQ : ∀ c, 1 ≤ c → ∀ G₁ G₂, (∀ i < c, G₁ i = G₂ i) → Q c G₁ = Q c G₂)
    (H : FormalSeries n) : ∀ (r : ℕ), 1 ≤ r → ∀ (m : ℕ), 3 ≤ m →
      ∑ js ∈ comps 3 r (m + 2 * r - 2), nestBracketLast
          (fun a => ∑ c ∈ Finset.Icc 1 (a - 2), opB lam (homEval (P c) H c (a - 2 + 2 * c)))
          (fun a => ∑ c ∈ Finset.Icc 1 (a - 2), homEval (Q c) H c (a - 2 + 2 * c)) js =
      ∑ s ∈ Finset.Icc r (m - 2), ∑ cs ∈ comps 1 r s,
        homEval (nestOpBLast lam P Q cs) H s (m - 2 + 2 * s) := by
  intro r hr; induction r with | zero => omega | succ r ih =>
    intro m hm
    let Fseq a := ∑ c ∈ Finset.Icc 1 (a - 2), opB lam (homEval (P c) H c (a - 2 + 2 * c))
    let Gseq a := ∑ c ∈ Finset.Icc 1 (a - 2), homEval (Q c) H c (a - 2 + 2 * c)
    let E cs s := homEval (nestOpBLast lam P Q cs) H s (m - 2 + 2 * s)
    change ∑ js ∈ comps 3 (r + 1) (m + 2 * (r + 1) - 2), nestBracketLast Fseq Gseq js =
      ∑ s ∈ Finset.Icc (r + 1) (m - 2), ∑ cs ∈ comps 1 (r + 1) s, E cs s
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [zero_add, mul_one, Nat.add_sub_cancel, comps_one, hm, ↓reduceIte,
        Finset.sum_singleton, nestBracketLast, Gseq]
      exact Finset.sum_congr rfl fun s hs => by
        have := (Finset.mem_Icc.mp hs).1; simp [this, E, nestOpBLast]
    · have hr1 : 1 ≤ r := by omega
      rw [show m + 2 * (r + 1) - 2 = m + 2 * r by omega, comps, sum_biUnion_cons]
      trans ∑ a ∈ Finset.Icc 3 (m - 1), ∑ c ∈ Finset.Icc 1 (m - 2), ∑ t ∈ Finset.Icc r (m - 2),
          ∑ cs ∈ comps 1 r t, poissonBracket (opB lam (homEval (P c) H c (a - 2 + 2 * c)))
            (homEval (nestOpBLast lam P Q cs) H t (m - a + 2 * t))
      · rw [← sum_Icc_comps_subset le_rfl (by omega : m - 1 ≤ m + 2 * r) (fun _ _ _ _ => by omega)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp ha).2
        rw [show ∑ rest ∈ comps 3 r (m + 2 * r - a), nestBracketLast Fseq Gseq (a :: rest) =
            poissonBracket (Fseq a) (∑ rest ∈ comps 3 r ((m + 2 - a) + 2 * r - 2),
              nestBracketLast Fseq Gseq rest) by
            rw [show (m + 2 - a) + 2 * r - 2 = m + 2 * r - a by omega, poissonBracket_sum_right]
            refine Finset.sum_congr rfl fun rest hrest => ?_
            have hlen := ((mem_comps_iff 3 r _ rest).mp hrest).1
            cases rest with | nil => simp at hlen; omega | cons _ _ => rfl,
          ih hr1 (m + 2 - a) (by omega), show m + 2 - a - 2 = m - a by omega]
        dsimp only [Fseq]; rw [poissonBracket_sum_left]
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun c hc hnot => by
          simp only [Finset.mem_Icc] at hc hnot
          rw [homEval_eq_zero_of_lt (P c) H (by omega), map_zero, poissonBracket_zero_left]).trans
          (Finset.sum_congr rfl fun c _ => ?_)
        rw [poissonBracket_sum_right]
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun t ht hnot => by
          simp only [Finset.mem_Icc] at ht hnot
          rw [Finset.sum_eq_zero fun _ _ => homEval_eq_zero_of_lt _ H (by omega),
            poissonBracket_zero_right]).trans
          (Finset.sum_congr rfl fun _ _ => poissonBracket_sum_right _ _ _)
      · rw [Finset.sum_comm]
        trans ∑ c ∈ Finset.Icc 1 (m - 2), ∑ t ∈ Finset.Icc r (m - 2), ∑ cs ∈ comps 1 r t,
            E (c :: cs) (c + t)
        · refine Finset.sum_congr rfl fun c hc => ?_; have hc1 := (Finset.mem_Icc.mp hc).1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t ht => ?_
          have := (Finset.mem_Icc.mp ht).1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun cs hcs => ?_
          rcases (mem_comps_iff 1 r t cs).mp hcs with ⟨hlen, hsum, hmin⟩
          rcases List.exists_cons_of_ne_nil (l := cs) (fun h => by simp [h] at hlen; omega) with
            ⟨c', r', rfl⟩
          change _ = homEval (fun G => poissonBracket (opB lam (P c G))
            (nestOpBLast lam P Q (c' :: r') (fun i => G (i + c)))) H (c + t) (m - 2 + 2 * (c + t))
          rw [homEval_poissonBracket (P₁ := fun G => opB lam (P c G))
            (P₂ := nestOpBLast lam P Q (c' :: r')) (s₁ := c) (s₂ := t)
            (fun _ _ h => congrArg (opB lam) (hP c hc1 _ _ h))
            (fun _ _ h => nestOpBLast_arg_congr lam
              (fun x hx => hP x (hmin x (List.mem_of_mem_dropLast hx)))
              (fun hh => hQ _ (hmin _ (List.getLast_mem hh))) (by simpa [hsum] using h)) H]
          simp_rw [show ∀ k₁, homEval (fun G => opB lam (P c G)) H c k₁ =
            opB lam (homEval (P c) H c k₁) from fun _ => (map_sum (opB lam) _ _).symm]
          rw [sum_Icc_shift (d := 2 * c - 2), show 3 + (2 * c - 2) = 2 * c + 1 by omega,
            show m - 1 + (2 * c - 2) = m - 3 + 2 * c by omega]
          refine (Finset.sum_congr rfl fun k hk => by
              simp only [Finset.mem_Icc] at hk; rw [show k - (2 * c - 2) - 2 + 2 * c = k by omega,
                show m - (k - (2 * c - 2)) + 2 * t = m - 2 + 2 * (c + t) - k by omega]).trans
            (Finset.sum_subset (fun _ hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
              fun k hk hnot => ?_)
          simp only [Finset.mem_Icc] at hk hnot
          by_cases h1 : k < 2 * c + 1
          · rw [homEval_eq_zero_of_lt (P c) H (by omega), map_zero, poissonBracket_zero_left]
          · rw [homEval_eq_zero_of_lt (nestOpBLast lam P Q (c' :: r')) H (by omega),
              poissonBracket_zero_right]
        · trans ∑ c ∈ Finset.Icc 1 (m - 2), ∑ s ∈ Finset.Icc (r + 1) (m - 2),
              ∑ cs ∈ comps 1 r (s - c), E (c :: cs) s
          · refine Finset.sum_congr rfl fun c hc => ?_; have := (Finset.mem_Icc.mp hc).1
            refine (Finset.sum_subset (s₁ := Finset.Icc r (m - 2 - c))
              (Finset.Icc_subset_Icc_right (by omega)) fun t ht hnot =>
                Finset.sum_eq_zero fun _ _ => by
                  simp only [Finset.mem_Icc] at ht hnot; exact homEval_eq_zero_of_lt _ H (by omega)
              ).symm.trans ?_
            rw [sum_Icc_shift (d := c)]
            refine (Finset.sum_congr rfl fun s hs => by
              have := (Finset.mem_Icc.mp hs).1; rw [show c + (s - c) = s by omega]).trans ?_
            by_cases hle : m - 2 < c
            · rw [show Finset.Icc (r + c) (m - 2 - c + c) = ∅ by
                  rw [Finset.Icc_eq_empty_iff]; omega, Finset.sum_empty]
              symm; exact Finset.sum_eq_zero fun s hs => by
                have := (Finset.mem_Icc.mp hs).2
                rw [comps_eq_empty_of_lt (by omega), Finset.sum_empty]
            · rw [show m - 2 - c + c = m - 2 by omega]
              exact sum_Icc_comps_subset (by omega) le_rfl fun _ _ _ _ => by omega
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s hs => ?_
            rw [comps, sum_biUnion_cons]
            exact (sum_Icc_comps_subset le_rfl (Finset.mem_Icc.mp hs).2
              fun _ _ _ _ => by omega).symm
private theorem lem_Lambda_gen (lam : Fin n → ℂ)
    (L : FormalSeries n →ₗ[ℂ] FormalSeries n) (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    PhiGen lam L H m =
      ∑ s ∈ Finset.Icc 1 (m - 2), homEval (opLambdaGen lam L s) H s (m - 2 + 2 * s) := by
  induction m using Nat.strong_induction_on with | ind m ih =>
    let Λ := opLambdaGen lam L; let LQ k G' := L (Λ k G')
    let Qpsi (c : ℕ) (G' : ℕ → FormalSeries n) := if c = 1 then G' 0 else 0
    rw [PhiGen_eq_of_ge_three lam L H hm]
    have hstep : ∀ {k : ℕ} (hk : 2 ≤ k) {G : ℕ → FormalSeries n}
        {Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n}
        (_ : ∀ c, 1 ≤ c → ∀ G₁ G₂, (∀ i < c, G₁ i = G₂ i) → Q c G₁ = Q c G₂)
        (_ : ∀ a, 3 ≤ a → a < m → G a =
          ∑ c ∈ Finset.Icc 1 (a - 2), homEval (Q c) H c (a - 2 + 2 * c)),
        ∑ js ∈ comps 3 k (m + 2 * k - 2),
            nestBracketLast (fun j => opB lam (PhiGen lam L H j)) G js =
          ∑ s ∈ Finset.Icc 2 (m - 2), ∑ cs ∈ comps 1 k s,
            homEval (nestOpBLast lam Λ Q cs) H s (m - 2 + 2 * s) := fun hk _ _ hQ hG => by
      rw [← sum_Icc_comps_subset hk le_rfl (fun _ _ _ _ => by omega),
        ← sum_comps_nestBracketLast_homEval lam (fun c _ _ _ h => opLambdaGen_arg_congr lam L c h)
          hQ H _ (by omega) m hm]
      refine Finset.sum_congr rfl fun js hjs => ?_
      rcases (mem_comps_iff 3 _ _ js).mp hjs with ⟨hlen, hsum, hmin⟩
      exact nestBracketLast_congr (fun a ha => by
          have ham : a < m := by
            have := mem_list_add_mul_le_sum hmin (List.mem_of_mem_dropLast ha); omega
          rw [ih a ham (hmin a (List.mem_of_mem_dropLast ha)), map_sum])
        (fun a ha => hG a (hmin a ha) (by have := mem_list_add_mul_le_sum hmin ha; omega))
    have hswap : ∀ (a d : ℕ) (f : ℕ → List ℕ → FormalSeries n), d ≤ 1 →
        ∑ r ∈ Finset.Icc a (m - 2 - d), (1 / (r.factorial : ℂ)) •
          ∑ s ∈ Finset.Icc 2 (m - 2), ∑ cs ∈ comps 1 r (s - d), f s cs =
        ∑ s ∈ Finset.Icc 2 (m - 2), ∑ r ∈ Finset.Icc a (s - d),
          (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s - d), f s cs := fun a d f hd => by
      simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have := (Finset.mem_Icc.mp hs).1; have := (Finset.mem_Icc.mp hs).2
      symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot => ?_
      simp only [Finset.mem_Icc] at hr hnot; rw [comps_eq_empty_of_lt (by omega), Finset.sum_empty]
    have hPsi : normPsi (fun j => opB lam (PhiGen lam L H j)) (fun j => homPart j H) m =
        homEval (Λ 1) H 1 (m - 2 + 2 * 1) + ∑ s ∈ Finset.Icc 2 (m - 2),
          ∑ r ∈ Finset.Icc 1 (s - 1), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s - 1),
            homEval (nestOpBLast lam Λ (fun _ G' => G' 0) (cs ++ [1])) H s (m - 2 + 2 * s) := by
      unfold normPsi; rw [show Finset.range (m - 2) = insert 0 (Finset.Icc 1 (m - 3)) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]
      congr 1
      · rw [show m - 2 + 2 * 1 = m by omega]
        simp [Λ, comps_one, hm, nestBracketLast, homEval, opLambdaGen_one]
      · rw [show m - 3 = m - 2 - 1 by omega, ← hswap 1 1 _ le_rfl]
        refine Finset.sum_congr rfl fun r hr => congrArg _ ?_; have hr1 := (Finset.mem_Icc.mp hr).1
        rw [show m + 2 * r = m + 2 * (r + 1) - 2 by omega, hstep (by omega)
          (Q := Qpsi) (fun c hc _ _ h => by
            dsimp only [Qpsi]; by_cases h1 : c = 1 <;> simp [h1, h 0 (by omega)])
          (fun a ha _ => by
            rw [Finset.sum_eq_single 1]
            · simp [Qpsi, homEval, comps_one, ha, show a - 2 + 2 * 1 = a by omega]
            · intro c _ hc; simp [Qpsi, homEval, hc]
            · exact fun h1 => (h1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim)]
        refine Finset.sum_congr rfl fun s hs => ?_; have := (Finset.mem_Icc.mp hs).1
        rw [sum_comps_add 1 r 1 s, Finset.sum_eq_single (s - 1)]
        · rw [show s - (s - 1) = 1 by omega, comps_one]
          simp only [le_rfl, ↓reduceIte, Finset.sum_singleton]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            nestOpBLast_congr lam (fun _ _ _ => rfl) (fun _ _ => by simp [Qpsi])
        · intro k₁ hk₁ hne; refine Finset.sum_eq_zero fun l₁ _ => ?_
          rw [comps_one]; split_ifs with h1
          · rw [Finset.sum_singleton]
            have hcl : s - k₁ ≠ 1 := by have := (Finset.mem_Icc.mp hk₁).2; omega
            exact Finset.sum_eq_zero fun _ _ =>
              nestOpBLast_append_eq_zero lam Λ Qpsi l₁ (fun _ => by simp [Qpsi, hcl]) _
          · simp
        · exact fun hnot => (hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)).elim
    have hTheta : normThetaHat (fun j => opB lam (PhiGen lam L H j))
          (fun j => L (PhiGen lam L H j)) m =
        -∑ s ∈ Finset.Icc 2 (m - 2), ∑ r ∈ Finset.Icc 2 s, (1 / (r.factorial : ℂ)) •
          ∑ cs ∈ comps 1 r s, homEval (nestOpBLast lam Λ LQ cs) H s (m - 2 + 2 * s) := by
      unfold normThetaHat; congr 1; have hsw := hswap 2 0
        (fun s cs => homEval (nestOpBLast lam Λ LQ cs) H s (m - 2 + 2 * s)) (by omega)
      simp only [Nat.sub_zero] at hsw; rw [← hsw]
      exact Finset.sum_congr rfl fun r hr => congrArg _ <| hstep (Finset.mem_Icc.mp hr).1
        (Q := LQ) (fun c _ _ _ h => congrArg L (opLambdaGen_arg_congr lam L c h))
        (fun a ha ham => by
          rw [ih a ham ha, map_sum]; exact Finset.sum_congr rfl fun _ _ => map_sum L _ _)
    rw [hPsi, hTheta, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ m - 2),
      Finset.sum_insert (by simp), add_assoc, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s hs => ?_; have := (Finset.mem_Icc.mp hs).1
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    simp only [homEval, Λ, LQ]
    simp_rw [opLambdaGen_succ_succ, Finset.sum_sub_distrib, Finset.smul_sum]
    congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
/-- **True Birkhoff Lemma 5.1**: for all $m \ge 3$,
$\Phi_m^{\mathrm{true}} = \sum_{s=1}^{m-2} (\Lambda_s^{\mathrm{true}})^{m-2+2s}$ and
$N_m = \sum_{s=1}^{m-2} \mathcal{A}((\Lambda_s^{\mathrm{true}})^{m-2+2s})$. -/
theorem lem_Lambda_true (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    PhiTrue lam H m =
        ∑ s ∈ Finset.Icc 1 (m - 2), homEval (opLambdaTrue lam s) H s (m - 2 + 2 * s) ∧
      NNorm lam H m =
        ∑ s ∈ Finset.Icc 1 (m - 2), opA lam (homEval (opLambdaTrue lam s) H s (m - 2 + 2 * s)) :=
  ⟨lem_Lambda_gen lam (LinearMap.id - opA lam) H hm, by
    rw [NNorm, PhiTrue, lem_Lambda_gen lam (LinearMap.id - opA lam) H hm, map_sum]; rfl⟩

/-- **Lemma 5.1** (`\label{lem:Lambda}`, equation (5.2)): for all $m \ge 3$,
$\Phi_m = \sum_{s=1}^{m-2} \Lambda_s^{m-2+2s}$. -/
theorem lem_Lambda (lam : Fin n → ℂ) (H : FormalSeries n) {m : ℕ} (hm : 3 ≤ m) :
    PhiTrue lam H m =
      ∑ s ∈ Finset.Icc 1 (m - 2), homEval (opLambdaTrue lam s) H s (m - 2 + 2 * s) :=
  (lem_Lambda_true lam H hm).1

end
end Papers.arxiv_2605_02839
