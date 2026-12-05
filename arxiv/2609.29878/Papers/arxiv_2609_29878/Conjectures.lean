module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.GroupTheory.FiniteAbelian.Olson
public import PaperLib.GroupTheory.FiniteAbelian.ZeroSumInvariants
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Conjectures, Open Problems, and Shared Invariant-Factor Helpers (`arXiv:2609.29878`)

Formalizes the conjectures and open problems discussed in Guoqing Wang,
*Disproving Conjectures on the Davenport and Narkiewicz Constants* (`arXiv:2609.29878`),
together with reusable invariant-factor and zero-sum-free padding helpers shared across the
counterexample constructions.

## Main declarations

- **Conjectures and problems**:
  - `Papers.«arxiv-2609.29878».GaoGeroldingerConjecture` (`\label{conj:upper-bound}`),
  - `Papers.«arxiv-2609.29878».NarkiewiczSliwaConjecture` (`\label{conj:narkiewicz-sliwa}`),
  - `Papers.«arxiv-2609.29878».RankBoundProblem` (`\label{prob:rank-bound}`),
  - `Papers.«arxiv-2609.29878».LinearRankBoundProblem`,
    `Papers.«arxiv-2609.29878».linearRankBoundProblem_def` (`\label{prob:rank-bound}`),
  - `Papers.«arxiv-2609.29878».EmdeBoasKruyswijkConjecture` (`\label{Con:EmdeKry}`),
  - `Papers.«arxiv-2609.29878».GirardConjecture` (`\label{conj:girard}`),
  - `Papers.«arxiv-2609.29878».liuSupremum`, `Papers.«arxiv-2609.29878».HasFiniteLiuSupremum`
    (`\label{prob:liu}`).
- **Shared invariant-factor and zero-sum-free padding helpers**:
  - `Papers.«arxiv-2609.29878».sum_invariantFactors_eq_smallInvariantFactorBound_add_rank`,
  - `Papers.«arxiv-2609.29878».sum_invariantFactors_sub_one_div_lt_rank`,
  - `Papers.«arxiv-2609.29878».invariantFactors_of_list_equiv`,
  - `Papers.«arxiv-2609.29878».invariantFactorDavenportBound_of_equiv_chain`,
  - `Papers.«arxiv-2609.29878».isInvariantFactorChain_replicate_append`,
  - `Papers.«arxiv-2609.29878».isInvariantFactorChain_map_mul`,
  - `Papers.«arxiv-2609.29878».piAppendAddEquiv`,
  - `Papers.«arxiv-2609.29878».piReplicateZModEquiv`,
  - `Papers.«arxiv-2609.29878».prodSubsingletonLeftAddEquiv`,
  - `Papers.«arxiv-2609.29878».piCastListEquiv`,
  - `Papers.«arxiv-2609.29878».ringEquivCongr_trans_self`,
  - `Papers.«arxiv-2609.29878».pad_zmod_zero_sum_free`,
  - `Papers.«arxiv-2609.29878».pad_pi_zmod_zero_sum_free`,
  - `Papers.«arxiv-2609.29878».splitSumPiAddEquiv`.

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- Section 1 (`lines 155–245`): `\label{conj:upper-bound}`, `\label{conj:narkiewicz-sliwa}`,
  `\label{prob:rank-bound}`, `\label{Con:EmdeKry}`.
- Section 4 (`line 1086`): identity $\sum_{i=1}^r n_i = d^*(G) + r(G)$.
- Section 5 (`lines 1122–1130`): `\label{conj:girard}`.
- Section 6 (`lines 1214–1217`): `\label{prob:liu}`.
-/

public section

namespace Papers.arxiv_2609_29878

open AddCommGroup AddCommMonoid

/-! ### 1. Conjectures and open problems -/

/-- The **Gao--Geroldinger upper-bound conjecture** (`\label{conj:upper-bound}`): every nontrivial
finite abelian group $G$ satisfies $D(G) - D^*(G) \le r(G) - 1$. -/
def GaoGeroldingerConjecture : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
    davenportConstant G - invariantFactorDavenportBound G ≤ AddGroup.rank G - 1

/-- Definitional unfolding of `GaoGeroldingerConjecture`. -/
theorem gaoGeroldingerConjecture_def :
    GaoGeroldingerConjecture =
      ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
        davenportConstant G - invariantFactorDavenportBound G ≤ AddGroup.rank G - 1 := by rfl

/-- The **Narkiewicz--Śliwa conjecture** (`\label{conj:narkiewicz-sliwa}`): for every nontrivial
finite abelian group $G = C_{n_1} \oplus \cdots \oplus C_{n_r}$ with $1 < n_1 \mid \cdots \mid n_r$,
$\mathsf{N}_1(G) = \sum_{i=1}^r n_i$. -/
def NarkiewiczSliwaConjecture : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
    narkiewiczConstant G 1 = (invariantFactors G).sum

/-- Definitional unfolding of `NarkiewiczSliwaConjecture`. -/
theorem narkiewiczSliwaConjecture_def :
    NarkiewiczSliwaConjecture =
      ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
        narkiewiczConstant G 1 = (invariantFactors G).sum := by rfl

/-- The **Geroldinger--Grynkiewicz--Zhong rank-bound problem** (`\label{prob:rank-bound}`):
does there exist $f : \mathbb{N} \to [0, \infty)$ such that $D(G) - D^*(G) \le f(r(G))$ for every
nontrivial finite abelian group $G$? -/
def RankBoundProblem : Prop :=
  ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧
    ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      ((davenportConstant G - invariantFactorDavenportBound G : ℕ) : ℝ) ≤ f (AddGroup.rank G)

/-- Definitional unfolding of `RankBoundProblem`. -/
theorem rankBoundProblem_def :
    RankBoundProblem =
      ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧
        ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
          ((davenportConstant G - invariantFactorDavenportBound G : ℕ) : ℝ) ≤
            f (AddGroup.rank G) := by rfl

/-- The **linear Geroldinger--Grynkiewicz--Zhong rank-bound problem** (`\label{prob:rank-bound}`,
second question): does there exist $c \ge 0$ such that $D(G) - D^*(G) \le c \cdot r(G)$ for
every nontrivial finite abelian group $G$? -/
def LinearRankBoundProblem : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
      ((davenportConstant G - invariantFactorDavenportBound G : ℕ) : ℝ) ≤
        c * (AddGroup.rank G : ℝ)

/-- Definitional unfolding of `LinearRankBoundProblem`. -/
theorem linearRankBoundProblem_def :
    LinearRankBoundProblem =
      ∃ c : ℝ, 0 ≤ c ∧
        ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
          ((davenportConstant G - invariantFactorDavenportBound G : ℕ) : ℝ) ≤
            c * (AddGroup.rank G : ℝ) := by rfl

/-- The **van Emde Boas--Kruyswijk conjecture** (`\label{Con:EmdeKry}`, 1969): for all integers
$n, r \ge 1$, $D((\mathbb{Z}/n\mathbb{Z})^r) = r(n - 1) + 1$. -/
def EmdeBoasKruyswijkConjecture : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 1 ≤ r → davenportConstant (Fin r → ZMod n) = r * (n - 1) + 1

/-- Definitional unfolding of `EmdeBoasKruyswijkConjecture`. -/
theorem emdeBoasKruyswijkConjecture_def :
    EmdeBoasKruyswijkConjecture =
      ∀ (n r : ℕ), 1 ≤ n → 1 ≤ r →
        davenportConstant (Fin r → ZMod n) = r * (n - 1) + 1 := by rfl

/-- **Girard's cross-number conjecture** (`\label{conj:girard}`, 2008): for every nontrivial finite
abelian group $G = C_{n_1} \oplus \cdots \oplus C_{n_r}$ ($1 < n_1 \mid \cdots \mid n_r$), every
zero-sum-free sequence $S$ over $G$ with $|S| \ge d^*(G)$ satisfies
$\mathsf{k}(S) \le \sum_{i=1}^r \frac{n_i - 1}{n_i}$. -/
def GirardConjecture : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (S : Multiset G),
    IsZeroSumFreeSeq S → smallInvariantFactorBound G ≤ S.card →
      crossNumber S ≤ ((invariantFactors G).map fun d : ℕ ↦ ((d - 1 : ℕ) : ℝ) / (d : ℝ)).sum

/-- Definitional unfolding of `GirardConjecture`. -/
theorem girardConjecture_def :
    GirardConjecture =
      ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (S : Multiset G),
        IsZeroSumFreeSeq S → smallInvariantFactorBound G ≤ S.card →
          crossNumber S ≤
            ((invariantFactors G).map fun d : ℕ ↦ ((d - 1 : ℕ) : ℝ) / (d : ℝ)).sum := by rfl

/-- The supremum $\sup_G \delta(G) / r(G)$ in $\overline{\mathbb{R}}$ (`EReal`) over all
nontrivial finite abelian groups $G$ (`\label{prob:liu}`). -/
noncomputable def liuSupremum : EReal :=
  sSup {x : EReal | ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
    x = (((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) : EReal)}

/-- Definitional unfolding of `liuSupremum`. -/
theorem liuSupremum_def :
    liuSupremum =
      sSup {x : EReal | ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
        x = (((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) : EReal)} := by rfl

/-- Finiteness assertion for Liu's supremum (`\label{prob:liu}`):
$\sup_G \delta(G)/r(G) < \infty$. -/
def HasFiniteLiuSupremum : Prop :=
  ∃ B : ℝ, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
    ((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) ≤ B

/-- Definitional unfolding of `HasFiniteLiuSupremum`. -/
theorem hasFiniteLiuSupremum_def :
    HasFiniteLiuSupremum =
      ∃ B : ℝ, ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G],
        ((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) ≤ B := by rfl

/-! ### 2. Invariant-factor sum identities and shared algebraic helpers -/

/-- Sum of invariant factors equals $d^*(G) + r(G)$ (`line 1086`). -/
theorem sum_invariantFactors_eq_smallInvariantFactorBound_add_rank (G : Type*) [AddCommGroup G]
    [Finite G] :
    (invariantFactors G).sum = smallInvariantFactorBound G + AddGroup.rank G := by
  rw [smallInvariantFactorBound_eq_sum_invariantFactors, rank_eq_length_invariantFactors]
  have hpos : ∀ d ∈ invariantFactors G, 1 ≤ d := fun d hd ↦
    (isInvariantFactorChain_invariantFactors G).pos hd
  suffices ∀ l : List ℕ, (∀ d ∈ l, 1 ≤ d) → l.sum = (l.map (fun d ↦ d - 1)).sum + l.length from
    this (invariantFactors G) hpos
  intro l
  induction l with
  | nil => intro _; simp
  | cons a rest ih =>
    intro hl
    rw [List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
    have ha : 1 ≤ a := hl a List.mem_cons_self
    have hrest := ih fun d hd ↦ hl d (List.mem_cons_of_mem a hd)
    omega

/-- Strict inequality $\sum_{i=1}^r \frac{n_i - 1}{n_i} < r(G)$ for every nontrivial finite
abelian group $G$ (`line 1128`). -/
theorem sum_invariantFactors_sub_one_div_lt_rank (G : Type*) [AddCommGroup G] [Finite G]
    [Nontrivial G] :
    ((invariantFactors G).map fun d : ℕ ↦ ((d - 1 : ℕ) : ℝ) / (d : ℝ)).sum <
      (AddGroup.rank G : ℝ) := by
  rw [rank_eq_length_invariantFactors]
  have hchain := isInvariantFactorChain_invariantFactors G
  have hne : invariantFactors G ≠ [] := by
    intro hnil
    let _ := invariantFactors_eq_nil_iff.mp hnil
    exact false_of_nontrivial_of_subsingleton G
  have hlt : ∀ d ∈ invariantFactors G, ((d - 1 : ℕ) : ℝ) / (d : ℝ) < 1 := by
    intro d hd
    have hd1 : 1 < d := hchain.one_lt hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [div_lt_one hd_pos]
    exact_mod_cast (by omega : d - 1 < d)
  suffices ∀ l : List ℕ, l ≠ [] → (∀ d ∈ l, ((d - 1 : ℕ) : ℝ) / (d : ℝ) < 1) →
      (l.map fun d : ℕ ↦ ((d - 1 : ℕ) : ℝ) / (d : ℝ)).sum < (l.length : ℝ) from
    this (invariantFactors G) hne hlt
  intro l
  induction l with
  | nil => intro h; exact (h rfl).elim
  | cons a rest ih =>
    intro _ hl
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_comm]
    have ha := hl a List.mem_cons_self
    rcases eq_or_ne rest [] with rfl | hrest_ne
    · simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_add]
      linarith
    · have hrest := ih hrest_ne fun d hd ↦ hl d (List.mem_cons_of_mem a hd)
      linarith

/-- Helper converting a list sum $\sum_{d \in l} (d - 1)$ to a `Fin l.length` sum. -/
theorem list_sum_map_sub_one_eq_fin_sum : ∀ (l : List ℕ),
    (l.map (fun d ↦ d - 1)).sum = ∑ i : Fin l.length, (l[i] - 1)
  | [] => by simp
  | a :: rest => by
    rw [List.map_cons, List.sum_cons, list_sum_map_sub_one_eq_fin_sum rest]
    exact (Fin.sum_univ_succ fun i : Fin (rest.length + 1) ↦ (a :: rest)[i] - 1).symm

/-- Identifying `invariantFactors G` from an isomorphism with a divisibility-chain product. -/
theorem invariantFactors_of_list_equiv {G : Type*} [AddCommGroup G] [Finite G]
    {d : List ℕ} (hd : IsInvariantFactorChain d)
    (e : G ≃+ ∀ i : Fin d.length, ZMod d[i]) :
    invariantFactors G = d :=
  invariantFactors_eq_iff.mpr ⟨hd, ⟨e⟩⟩

/-- Exact formula for `invariantFactorDavenportBound G` from an invariant-factor decomposition. -/
theorem invariantFactorDavenportBound_of_equiv_chain {G : Type*} [AddCommGroup G] [Finite G]
    {d : List ℕ} (hd : IsInvariantFactorChain d)
    (e : G ≃+ ∀ i : Fin d.length, ZMod d[i]) :
    invariantFactorDavenportBound G = 1 + ∑ i : Fin d.length, (d[i] - 1) := by
  rw [invariantFactorDavenportBound_def, invariantFactors_of_list_equiv hd e,
    list_sum_map_sub_one_eq_fin_sum]

/-- Prepending `k` copies of `m > 1` to an invariant-factor chain whose entries are multiples
of `m` yields an invariant-factor chain. -/
theorem isInvariantFactorChain_replicate_append {m : ℕ} (hm : 1 < m) :
    ∀ {l : List ℕ}, IsInvariantFactorChain l → (∀ x ∈ l, m ∣ x) →
      ∀ k : ℕ, IsInvariantFactorChain (List.replicate k m ++ l)
  | l, hl, hm_dvd, 0 => by simpa using hl
  | l, hl, hm_dvd, k + 1 => by
    have ih := isInvariantFactorChain_replicate_append hm hl hm_dvd k
    rw [List.replicate_succ, List.cons_append]
    rw [isInvariantFactorChain_iff] at ih ⊢
    refine ⟨?_, ih.2.cons fun y hy ↦ ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hm
      · exact ih.1 x hx'
    · rcases List.mem_append.mp (List.mem_of_mem_head? hy) with hy' | hy'
      · rw [(List.mem_replicate.mp hy').2]
      · exact hm_dvd y hy'

/-- Scaling an invariant-factor chain by `m` preserves `IsInvariantFactorChain` when all scaled
entries exceed `1`. -/
theorem isInvariantFactorChain_map_mul {m : ℕ} :
    ∀ {l : List ℕ}, IsInvariantFactorChain l →
      (∀ x ∈ l, 1 < m * x) → IsInvariantFactorChain (l.map (m * ·))
  | [], _, _ => isInvariantFactorChain_nil
  | [x], _, hx => isInvariantFactorChain_singleton_iff.mpr (hx x (by simp))
  | x :: y :: rest, hl, hgt => by
    rw [List.map_cons, List.map_cons, isInvariantFactorChain_cons_cons_iff]
    rw [isInvariantFactorChain_cons_cons_iff] at hl
    refine ⟨hgt x (by simp), mul_dvd_mul_left m hl.2.1,
      isInvariantFactorChain_map_mul hl.2.2 fun z hz ↦ hgt z (List.mem_cons_of_mem x hz)⟩

/-- Additive equivalence splitting a dependent `ZMod` product along `l₁ ++ l₂`. -/
def piAppendAddEquiv {l₁ l₂ : List ℕ} :
    (∀ i : Fin l₁.length, ZMod l₁[i]) × (∀ j : Fin l₂.length, ZMod l₂[j]) ≃+
      ∀ k : Fin (l₁ ++ l₂).length, ZMod (l₁ ++ l₂)[k] := by
  induction l₁ with
  | nil =>
    refine
      { toFun := fun p k ↦ p.2 (Fin.cast (by simp) k)
        invFun := fun h ↦ (fun i ↦ i.elim0, fun j ↦ h (Fin.cast (by simp) j))
        left_inv := fun p ↦ Prod.ext (funext fun i ↦ i.elim0) rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  | cons a rest ih =>
    let step : ZMod a × (∀ i : Fin rest.length, ZMod rest[i]) ≃+
        ∀ i : Fin (a :: rest).length, ZMod (a :: rest)[i] :=
      { toFun := fun p ↦ Fin.cases p.1 p.2
        invFun := fun f ↦ (f ⟨0, by simp⟩, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
        right_inv := fun f ↦ funext (Fin.cases rfl (fun _ ↦ rfl))
        map_add' := fun _ _ ↦ funext (Fin.cases rfl (fun _ ↦ rfl)) }
    let stepAll : ZMod a × (∀ k : Fin (rest ++ l₂).length, ZMod (rest ++ l₂)[k]) ≃+
        ∀ k : Fin ((a :: rest) ++ l₂).length, ZMod ((a :: rest) ++ l₂)[k] :=
      { toFun := fun p ↦ Fin.cases p.1 p.2
        invFun := fun f ↦ (f ⟨0, by simp⟩, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
        right_inv := fun f ↦ funext (Fin.cases rfl (fun _ ↦ rfl))
        map_add' := fun _ _ ↦ funext (Fin.cases rfl (fun _ ↦ rfl)) }
    exact ((step.symm.prodCongr (.refl _)).trans AddEquiv.prodAssoc).trans
      (((AddEquiv.refl _).prodCongr ih).trans stepAll)

/-- Round-trip identity for `ZMod.ringEquivCongr`. -/
theorem ringEquivCongr_trans_self {a b : ℕ} (h₁ : a = b) (h₂ : b = a) (x : ZMod a) :
    ZMod.ringEquivCongr h₂ (ZMod.ringEquivCongr h₁ x) = x := by
  subst h₁; simp

/-- Reindexing equivalence between `Fin k → ZMod m` and the dependent `List.replicate k m`
product. -/
def piReplicateZModEquiv {k m : ℕ} :
    (Fin k → ZMod m) ≃+
      ∀ i : Fin (List.replicate k m).length, ZMod (List.replicate k m)[i] :=
  let hlen : (List.replicate k m).length = k := List.length_replicate (n := k) (a := m)
  { toFun := fun f i ↦
      ZMod.ringEquivCongr (List.getElem_replicate (n := k) (a := m) i.isLt).symm
        (f (Fin.cast hlen i))
    invFun := fun g i ↦
      ZMod.ringEquivCongr
        (List.getElem_replicate (n := k) (a := m) (Fin.cast hlen.symm i).isLt)
        (g (Fin.cast hlen.symm i))
    left_inv := fun f ↦ funext fun i ↦ ringEquivCongr_trans_self _ _ (f i)
    right_inv := fun g ↦ funext fun i ↦ ringEquivCongr_trans_self _ _ (g i)
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp }

/-- Dropping a `Subsingleton` left factor in an additive product. -/
def prodSubsingletonLeftAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Subsingleton A] : (A × B) ≃+ B where
  toFun p := p.2
  invFun b := (0, b)
  left_inv p := Prod.ext (Subsingleton.elim 0 p.1) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Transporting a dependent `ZMod` product along a list equality `l₁ = l₂`. -/
def piCastListEquiv {l₁ l₂ : List ℕ} (h : l₁ = l₂) :
    AddEquiv (∀ i : Fin l₁.length, ZMod l₁[i]) (∀ j : Fin l₂.length, ZMod l₂[j]) :=
  { toFun := fun f j ↦ ZMod.ringEquivCongr (by subst h; rfl) (f (Fin.cast (by subst h; rfl) j))
    invFun := fun g i ↦ ZMod.ringEquivCongr (by subst h; rfl) (g (Fin.cast (by subst h; rfl) i))
    left_inv := fun f ↦ funext fun i ↦ ringEquivCongr_trans_self _ _ (f i)
    right_inv := fun g ↦ funext fun j ↦ ringEquivCongr_trans_self _ _ (g j)
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp }

/-- Splitting `Fin c → M` into `(Fin a → M) × (Fin b → M)` when `a + b = c`. -/
def splitSumPiAddEquiv {a b c : ℕ} {M : Type*} [AddCommGroup M] (h : a + b = c) :
    ((Fin a → M) × (Fin b → M)) ≃+ (Fin c → M) :=
  { toFun := fun ⟨f, g⟩ ↦ Sum.elim f g ∘ (finSumFinEquiv.trans (Fin.castOrderIso h).toEquiv).symm
    invFun := fun k ↦
      (fun i ↦ k (Fin.cast h (finSumFinEquiv (Sum.inl i))),
       fun j ↦ k (Fin.cast h (finSumFinEquiv (Sum.inr j))))
    left_inv := fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
    right_inv := fun k ↦ funext fun idx ↦ by
      dsimp only
      let e := finSumFinEquiv.trans (Fin.castOrderIso h).toEquiv
      have hidx : idx = e (e.symm idx) := (e.apply_symm_apply idx).symm
      rcases hs : e.symm idx with i | j
      · have : idx = Fin.cast h (finSumFinEquiv (Sum.inl i)) := by rw [hidx, hs]; rfl
        rw [this]; simp
      · have : idx = Fin.cast h (finSumFinEquiv (Sum.inr j)) := by rw [hidx, hs]; rfl
        rw [this]; simp
    map_add' := fun ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ ↦ funext fun idx ↦ by
      dsimp only
      change Sum.elim (f₁ + f₂) (g₁ + g₂)
          ((finSumFinEquiv.trans (Fin.castOrderIso h).toEquiv).symm idx) =
        Sum.elim f₁ g₁ ((finSumFinEquiv.trans (Fin.castOrderIso h).toEquiv).symm idx) +
          Sum.elim f₂ g₂ ((finSumFinEquiv.trans (Fin.castOrderIso h).toEquiv).symm idx)
      rcases (finSumFinEquiv.trans (Fin.castOrderIso h).toEquiv).symm idx with _ | _ <;> rfl }

/-- Concatenating two zero-sum-free tuples in independent direct summands `A` and `B`. -/
theorem pad_zmod_zero_sum_free {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {n₁ n₂ : ℕ} {s₁ : Fin n₁ → A} {s₂ : Fin n₂ → B}
    (hs₁ : IsZeroSumFree s₁) (hs₂ : IsZeroSumFree s₂) :
    IsZeroSumFree
      (Sum.elim (fun i ↦ (s₁ i, (0 : B))) (fun j ↦ ((0 : A), s₂ j)) ∘ finSumFinEquiv.symm) := by
  rw [isZeroSumFree_iff]
  intro S hSne hsum
  let S' := S.map finSumFinEquiv.symm.toEmbedding
  have hsum' : (∑ i ∈ S'.toLeft, (s₁ i, (0 : B))) + ∑ j ∈ S'.toRight, ((0 : A), s₂ j) = 0 := by
    have hmap : ∑ k ∈ S, (Sum.elim (fun i ↦ (s₁ i, (0 : B)))
        (fun j ↦ ((0 : A), s₂ j)) ∘ finSumFinEquiv.symm) k =
        ∑ x ∈ S', Sum.elim (fun i ↦ (s₁ i, (0 : B))) (fun j ↦ ((0 : A), s₂ j)) x := by
      simp [S', Finset.sum_map]
    rw [← Finset.toLeft_disjSum_toRight (u := S'), Finset.sum_disjSum] at hmap
    simpa using hmap.symm.trans hsum
  have h1 : ∑ i ∈ S'.toLeft, s₁ i = 0 := by
    have := congrArg Prod.fst hsum'
    simpa [Prod.fst_sum] using this
  have h2 : ∑ j ∈ S'.toRight, s₂ j = 0 := by
    have := congrArg Prod.snd hsum'
    simpa [Prod.snd_sum] using this
  have hL : S'.toLeft = ∅ := by
    by_contra hne
    exact isZeroSumFree_iff.mp hs₁ S'.toLeft (Finset.nonempty_iff_ne_empty.mpr hne) h1
  have hR : S'.toRight = ∅ := by
    by_contra hne
    exact isZeroSumFree_iff.mp hs₂ S'.toRight (Finset.nonempty_iff_ne_empty.mpr hne) h2
  have hS' : S' = ∅ := by
    rw [← Finset.toLeft_disjSum_toRight (u := S'), hL, hR]; rfl
  exact (Finset.map_nonempty.mpr hSne).ne_empty hS'

/-- Extending a zero-sum-free sequence in `G` by `r * (m - 1)` basis elements in
`Fin r → ZMod m`. -/
theorem pad_pi_zmod_zero_sum_free {G : Type*} [AddCommGroup G] {r n m : ℕ}
    {s : Fin n → G} (hs : IsZeroSumFree s) :
    ∃ t : Fin (n + r * (m - 1)) → G × (Fin r → ZMod m), IsZeroSumFree t := by
  let ePad : Fin (r * (m - 1)) → Fin r → ZMod m :=
    fun idx ↦ Pi.single (finProdFinEquiv.symm idx).1 1
  have hePad : IsZeroSumFree ePad := by
    rw [isZeroSumFree_iff]
    intro S hSne hsum
    obtain ⟨idx₀, hidx₀⟩ := hSne
    let i₀ := (finProdFinEquiv.symm idx₀).1
    let Si := S.filter fun idx ↦ (finProdFinEquiv.symm idx).1 = i₀
    have hSi_ne : Si.Nonempty := ⟨idx₀, Finset.mem_filter.mpr ⟨hidx₀, rfl⟩⟩
    have hSi_le : Si.card ≤ m - 1 := by
      have hinj : Set.InjOn (fun idx ↦ (finProdFinEquiv.symm idx).2)
          (Si : Set (Fin (r * (m - 1)))) := by
        intro a ha b hb hab
        simp only [Si, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
        exact finProdFinEquiv.symm.injective (Prod.ext (ha.2.trans hb.2.symm) hab)
      calc Si.card = (Si.image fun idx ↦ (finProdFinEquiv.symm idx).2).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin (m - 1)) := Finset.card_le_univ _
        _ = m - 1 := Fintype.card_fin _
    have hcoord := congrFun hsum i₀
    simp only [Finset.sum_apply, Pi.zero_apply, ePad] at hcoord
    have hsum_si :
        (∑ idx ∈ S, (Pi.single (M := fun _ : Fin r ↦ ZMod m)
          (finProdFinEquiv.symm idx).1 (1 : ZMod m)) i₀) = (Si.card : ZMod m) := by
      calc (∑ idx ∈ S, (Pi.single (M := fun _ : Fin r ↦ ZMod m)
            (finProdFinEquiv.symm idx).1 (1 : ZMod m)) i₀)
          = ∑ idx ∈ S, if (finProdFinEquiv.symm idx).1 = i₀ then (1 : ZMod m) else 0 := by
              refine Finset.sum_congr rfl fun idx _ ↦ ?_
              simp [Pi.single_apply, eq_comm]
        _ = (Si.card : ZMod m) := by
              rw [← Finset.sum_filter]
              simp [Si]
    rw [hsum_si] at hcoord
    have hdvd : m ∣ Si.card := (ZMod.natCast_eq_zero_iff Si.card m).mp hcoord
    have hpos : 0 < Si.card := Finset.card_pos.mpr hSi_ne
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  refine ⟨_, pad_zmod_zero_sum_free hs hePad⟩

end Papers.arxiv_2609_29878

end
