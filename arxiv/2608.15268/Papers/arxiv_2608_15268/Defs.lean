module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Vu, "V-numbers of symbolic powers of
   cover ideals of graphs", arXiv:2608.15268, https://arxiv.org/abs/2608.15268. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Core Definitions for Local and Global V-Numbers and Graph Covers

This module defines the local $v$-number `localVNumber`, the global $v$-number `vNumber`,
monomial coordinate degree `primeDegree` relative to an ideal, combinatorial $t$-covers
(`IsTCover`, `IsPTightCover`, `IsPAlmostCover`), the minimal $P$-tight $t$-cover weight `gamma`,
$P$-admissible independent sets (`IsPAdmissible`), and the open question on ordinary powers of
cover ideals of bipartite graphs.

## Main declarations

* `Papers.«arxiv-2608.15268».localVNumber`, `Papers.«arxiv-2608.15268».vNumber`: local and global
  $v$-numbers of an ideal in `MvPolynomial V k`.
* `Papers.«arxiv-2608.15268».primeDegree`: coordinate-sum degree $\deg_P(\alpha)$ of a monomial
  exponent `α` at a prime ideal `P`.
* `Papers.«arxiv-2608.15268».IsTCover`, `Papers.«arxiv-2608.15268».IsPTightCover`,
  `Papers.«arxiv-2608.15268».IsPAlmostCover`, `Papers.«arxiv-2608.15268».gamma`: $t$-covers,
  $P$-tight $t$-covers, $P$-almost $t$-covers, and $\gamma_{t,P}(G)$.
* `Papers.«arxiv-2608.15268».IsPAdmissible`: $P$-admissible independent sets of a graph.
* `Papers.«arxiv-2608.15268».BipartiteOrdinaryPowerVNumberLinearQuestion`: open problem asking
  whether $v(J(G)^t)$ is linear for all $t \ge 1$ when $G$ is bipartite.

## Source correspondence

* `vNumberSymbolic.tex:120-126` (Section 1): `localVNumber`, `vNumber`.
* `vNumberSymbolic.tex:130-146` (Section 1 Definitions): `IsTCover`, `IsPTightCover`,
  `IsPAlmostCover`, `gamma`.
* `vNumberSymbolic.tex:168-171` (Section 2.1): `primeDegree`.
* `vNumberSymbolic.tex:497-499` (Section 2.4 Definition): `IsPAdmissible`.
* `vNumberSymbolic.tex:547-548` (Section 3 Question):
  `BipartiteOrdinaryPowerVNumberLinearQuestion`.
-/

public section

namespace Papers.arxiv_2608_15268

/-! ### 1. Local and global v-numbers -/

section VNumber

variable {V k : Type*} [CommSemiring k]

/-- The local $v$-number $v_P(I) = \min \{d \ge 0 \mid \exists f \in S_d, I : f = P\}$ of an
ideal `I` at `P` in `MvPolynomial V k`, returning `⊤` in `ℕ∞` if no such homogeneous element
exists. -/
noncomputable def localVNumber (I P : Ideal (MvPolynomial V k)) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ f : MvPolynomial V k,
    f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V k)) = P), (d : ℕ∞)

/-- Definitional unfolding of `localVNumber`. -/
lemma localVNumber_def (I P : Ideal (MvPolynomial V k)) :
    localVNumber I P =
      ⨅ (d : ℕ) (_ : ∃ f : MvPolynomial V k,
        f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V k)) = P), (d : ℕ∞) :=
  (rfl)

/-- If `f` is homogeneous of degree `d` and `I.colon {f} = P`, then `localVNumber I P ≤ d`. -/
theorem localVNumber_le_of_isHomogeneous_colon {I P : Ideal (MvPolynomial V k)} {d : ℕ}
    {f : MvPolynomial V k} (hf : f.IsHomogeneous d)
    (hcol : I.colon ({f} : Set (MvPolynomial V k)) = P) :
    localVNumber I P ≤ d := by
  rw [localVNumber_def]
  exact iInf₂_le d ⟨f, hf, hcol⟩

/-- Lower bound criterion for `localVNumber I P`. -/
theorem le_localVNumber_iff {I P : Ideal (MvPolynomial V k)} {m : ℕ∞} :
    m ≤ localVNumber I P ↔
      ∀ (d : ℕ) (f : MvPolynomial V k),
        f.IsHomogeneous d → I.colon ({f} : Set (MvPolynomial V k)) = P → m ≤ d := by
  rw [localVNumber_def, le_iInf_iff]
  refine forall_congr' fun d ↦ ?_
  rw [le_iInf_iff]
  exact ⟨fun h f hf hcol ↦ h ⟨f, hf, hcol⟩, fun h ⟨f, hf, hcol⟩ ↦ h f hf hcol⟩

/-- If some homogeneous polynomial realizes `I.colon {f} = P`, then `localVNumber I P ≠ ⊤`. -/
theorem localVNumber_ne_top_of_exists {I P : Ideal (MvPolynomial V k)}
    (h : ∃ (d : ℕ) (f : MvPolynomial V k),
      f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V k)) = P) :
    localVNumber I P ≠ ⊤ := by
  obtain ⟨d, f, hf, hcol⟩ := h
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top d) (localVNumber_le_of_isHomogeneous_colon hf hcol)

/-- Whenever `localVNumber I P ≠ ⊤`, there exist `d : ℕ` and a homogeneous `f` of degree `d`
achieving `I.colon {f} = P` and `localVNumber I P = d`. -/
theorem exists_isHomogeneous_colon_eq_of_localVNumber_ne_top {I P : Ideal (MvPolynomial V k)}
    (hne : localVNumber I P ≠ ⊤) :
    ∃ (d : ℕ) (f : MvPolynomial V k),
      (d : ℕ∞) = localVNumber I P ∧ f.IsHomogeneous d ∧
        I.colon ({f} : Set (MvPolynomial V k)) = P := by
  have hex : ∃ d : ℕ, ∃ f : MvPolynomial V k,
      f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V k)) = P := by
    by_contra hnot
    push Not at hnot
    apply hne
    rw [localVNumber_def]
    refine eq_top_iff.mpr (le_iInf fun d ↦ le_iInf fun ⟨f, hf, hcol⟩ ↦ ?_)
    exact (hnot d f hf hcol).elim
  classical
  let d₀ : ℕ := Nat.find hex
  obtain ⟨f₀, hf₀, hcol₀⟩ := Nat.find_spec hex
  refine ⟨d₀, f₀, le_antisymm ?_ (localVNumber_le_of_isHomogeneous_colon hf₀ hcol₀), hf₀, hcol₀⟩
  rw [le_localVNumber_iff]
  intro d f hf hcol
  exact Nat.cast_le.mpr (Nat.find_min' hex ⟨f, hf, hcol⟩)

/-- If `localVNumber I P = (d : ℕ)`, there is a homogeneous polynomial of degree `d` realizing
`I.colon {f} = P`. -/
theorem exists_isHomogeneous_colon_eq_of_localVNumber_eq {I P : Ideal (MvPolynomial V k)}
    {d : ℕ} (h : localVNumber I P = d) :
    ∃ f : MvPolynomial V k,
      f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V k)) = P := by
  have hne : localVNumber I P ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top d
  obtain ⟨d₀, f, hd₀, hf, hcol⟩ := exists_isHomogeneous_colon_eq_of_localVNumber_ne_top hne
  have hdeq : d₀ = d := Nat.cast_injective (hd₀.trans h)
  exact ⟨f, hdeq ▸ hf, hcol⟩

/-- The global $v$-number $v(I) = \min_{P \in \mathrm{Ass}(I)} v_P(I)$ of an ideal `I` in
`MvPolynomial V k`. -/
noncomputable def vNumber (I : Ideal (MvPolynomial V k)) : ℕ∞ :=
  ⨅ (P : Ideal (MvPolynomial V k)) (_ : P ∈ I.associatedPrimes), localVNumber I P

/-- Definitional unfolding of `vNumber`. -/
lemma vNumber_def (I : Ideal (MvPolynomial V k)) :
    vNumber I =
      ⨅ (P : Ideal (MvPolynomial V k)) (_ : P ∈ I.associatedPrimes), localVNumber I P :=
  (rfl)

/-- For every associated prime `P ∈ I.associatedPrimes`, `vNumber I ≤ localVNumber I P`. -/
theorem vNumber_le_localVNumber {I P : Ideal (MvPolynomial V k)}
    (hP : P ∈ I.associatedPrimes) :
    vNumber I ≤ localVNumber I P := by
  rw [vNumber_def]
  exact iInf₂_le P hP

/-- Lower bound criterion for `vNumber I`. -/
theorem le_vNumber_iff {I : Ideal (MvPolynomial V k)} {m : ℕ∞} :
    m ≤ vNumber I ↔ ∀ P ∈ I.associatedPrimes, m ≤ localVNumber I P := by
  rw [vNumber_def, le_iInf₂_iff]

/-- If `vNumber I ≠ ⊤`, then the minimum defining `vNumber I` is attained at some associated prime
`P ∈ I.associatedPrimes`. -/
theorem exists_mem_associatedPrimes_localVNumber_eq_vNumber {I : Ideal (MvPolynomial V k)}
    (hne : vNumber I ≠ ⊤) :
    ∃ P ∈ I.associatedPrimes, localVNumber I P = vNumber I := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
  have hlt : vNumber I < ((d + 1 : ℕ) : ℕ∞) := by
    rw [← hd]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self d)
  rw [vNumber_def] at hlt
  have hex : ∃ P ∈ I.associatedPrimes, localVNumber I P < ((d + 1 : ℕ) : ℕ∞) := by
    by_contra hnot
    push Not at hnot
    exact absurd hlt (not_lt_of_ge (le_iInf₂ fun P hP ↦ hnot P hP))
  obtain ⟨P, hP, hPlt⟩ := hex
  refine ⟨P, hP, le_antisymm ?_ (vNumber_le_localVNumber hP)⟩
  rw [← hd]
  rcases eq_or_ne (localVNumber I P) ⊤ with htop | hPne
  · rw [htop] at hPlt
    exact absurd hPlt (not_lt_of_ge le_top)
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hPne
    rw [← hm] at hPlt ⊢
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hPlt))

end VNumber

/-! ### 2. Monomial degree at a prime ideal -/

section PrimeDegree

/-- For a monomial exponent `α : V →₀ ℕ` and ideal `P : Ideal (MvPolynomial V k)`,
`primeDegree P α = ∑_{X v ∈ P} α v` is the $P$-degree $\deg_P(x^\alpha)$. -/
noncomputable def primeDegree {V k : Type*} [CommSemiring k] [Fintype V]
    (P : Ideal (MvPolynomial V k)) (α : V →₀ ℕ) : ℕ := by
  classical
  exact ∑ v : V, if (MvPolynomial.X v : MvPolynomial V k) ∈ P then α v else 0

/-- Definitional unfolding of `primeDegree`. -/
lemma primeDegree_def {V k : Type*} [CommSemiring k] [Fintype V]
    (P : Ideal (MvPolynomial V k)) (α : V →₀ ℕ) :
    primeDegree P α =
      let _ := Classical.decPred fun v : V ↦ (MvPolynomial.X v : MvPolynomial V k) ∈ P
      ∑ v : V, if (MvPolynomial.X v : MvPolynomial V k) ∈ P then α v else 0 :=
  (rfl)

/-- `primeDegree P` is additive in the exponent vector `α`. -/
@[simp]
theorem primeDegree_add {V k : Type*} [CommSemiring k] [Fintype V]
    (P : Ideal (MvPolynomial V k)) (α β : V →₀ ℕ) :
    primeDegree P (α + β) = primeDegree P α + primeDegree P β := by
  classical
  simp only [primeDegree_def, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- Evaluating `primeDegree P` on a single-variable exponent `Finsupp.single v 1`. -/
@[simp]
theorem primeDegree_single_one {V k : Type*} [CommSemiring k] [Fintype V]
    (P : Ideal (MvPolynomial V k)) (v : V) :
    primeDegree P (Finsupp.single v 1) =
      let _ := Classical.dec (MvPolynomial.X v ∈ P)
      if (MvPolynomial.X v : MvPolynomial V k) ∈ P then 1 else 0 := by
  classical
  rw [primeDegree_def, Finset.sum_eq_single v]
  · split_ifs <;> simp
  · intro u _ huv
    split_ifs
    · exact Finsupp.single_eq_of_ne huv
    · rfl
  · intro hv
    exact (hv (Finset.mem_univ v)).elim

/-- `primeDegree` is monotone in the exponent vector `α`. -/
theorem primeDegree_mono {V k : Type*} [CommSemiring k] [Fintype V]
    (P : Ideal (MvPolynomial V k)) {α β : V →₀ ℕ} (h : α ≤ β) :
    primeDegree P α ≤ primeDegree P β := by
  classical
  rw [primeDegree_def, primeDegree_def]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs
  · exact h v
  · exact le_rfl

/-- `primeDegree` is bounded above by `α.degree`. -/
theorem primeDegree_le_degree {V k : Type*} [CommSemiring k] [Fintype V]
    (P : Ideal (MvPolynomial V k)) (α : V →₀ ℕ) :
    primeDegree P α ≤ α.degree := by
  classical
  have hdeg : α.degree = ∑ v : V, α v := by
    rw [Finsupp.degree_apply]
    exact Finsupp.sum_fintype α (fun _ n ↦ n) fun _ ↦ rfl
  rw [primeDegree_def, hdeg]
  exact Finset.sum_le_sum fun v _ ↦ by split_ifs <;> simp

/-- For a coordinate variable ideal `coordVarIdeal k S` over a nontrivial semiring `k`,
`primeDegree (coordVarIdeal k S) α` sums `α v` over `v ∈ S`. -/
theorem primeDegree_coordVarIdeal {V k : Type*} [CommSemiring k] [Nontrivial k] [Fintype V]
    (S : Set V) [DecidablePred (· ∈ S)] (α : V →₀ ℕ) :
    primeDegree (MvPolynomial.coordVarIdeal k S) α =
      ∑ v : V, if v ∈ S then α v else 0 := by
  classical
  rw [primeDegree_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmem :
      (MvPolynomial.X v : MvPolynomial V k) ∈ MvPolynomial.coordVarIdeal k S ↔ v ∈ S := by
    refine ⟨fun h ↦ ?_,
      fun hv ↦ MvPolynomial.coordVarIdeal_def k S ▸ Ideal.subset_span ⟨v, hv, rfl⟩⟩
    rw [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_X] at h
    obtain ⟨w, hwS, hne⟩ := h (Finsupp.single v 1) (Finset.mem_singleton_self _)
    exact (Finsupp.single_apply_ne_zero.mp hne).1.symm ▸ hwS
  simp [hmem]

/-- For distinct vertices `i ≠ j`, `primeDegree (coordVarIdeal k {i, j}) α = α i + α j`. -/
@[simp]
theorem primeDegree_coordVarIdeal_pair {V k : Type*} [CommSemiring k] [Nontrivial k] [Fintype V]
    {i j : V} (hij : i ≠ j) (α : V →₀ ℕ) :
    primeDegree (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) α = α i + α j := by
  classical
  rw [primeDegree_coordVarIdeal]
  rw [Finset.sum_eq_add i j hij]
  · simp
  · intro c _ hci
    simp [hci.1, hci.2]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end PrimeDegree

/-! ### 3. Graph t-covers, tight covers, almost covers, gamma, and P-admissible sets -/

section Covers

variable {V : Type*}

/-- A vector `a : V → ℕ` is a **$t$-cover** of `G` if `a u + a v ≥ t` for every edge `G.Adj u v`.
-/
def IsTCover (G : SimpleGraph V) (t : ℕ) (a : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → t ≤ a u + a v

/-- Definitional unfolding of `IsTCover`. -/
lemma isTCover_def (G : SimpleGraph V) (t : ℕ) (a : V → ℕ) :
    IsTCover G t a = (∀ ⦃u v : V⦄, G.Adj u v → t ≤ a u + a v) :=
  (rfl)

/-- Characterization of `IsTCover`. -/
@[simp]
lemma isTCover_iff {G : SimpleGraph V} {t : ℕ} {a : V → ℕ} :
    IsTCover G t a ↔ ∀ ⦃u v : V⦄, G.Adj u v → t ≤ a u + a v := by
  rw [isTCover_def]

/-- A $t$-cover `a` is a **$P$-tight $t$-cover** (where `P = {i, j}`) if `a i + a j = t`. -/
def IsPTightCover (G : SimpleGraph V) (i j : V) (t : ℕ) (a : V → ℕ) : Prop :=
  IsTCover G t a ∧ a i + a j = t

/-- Definitional unfolding of `IsPTightCover`. -/
lemma isPTightCover_def (G : SimpleGraph V) (i j : V) (t : ℕ) (a : V → ℕ) :
    IsPTightCover G i j t a = (IsTCover G t a ∧ a i + a j = t) :=
  (rfl)

/-- Characterization of `IsPTightCover`. -/
@[simp]
lemma isPTightCover_iff {G : SimpleGraph V} {i j : V} {t : ℕ} {a : V → ℕ} :
    IsPTightCover G i j t a ↔ IsTCover G t a ∧ a i + a j = t := by
  rw [isPTightCover_def]

/-- A vector `a : V → ℕ` is a **$P$-almost $t$-cover** (where `P = {i, j}`) if `a i + a j = t - 1`
and `a u + a v ≥ t` for every edge `s(u, v) ≠ s(i, j)`. -/
def IsPAlmostCover (G : SimpleGraph V) (i j : V) (t : ℕ) (a : V → ℕ) : Prop :=
  a i + a j = t - 1 ∧ ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ≠ s(i, j) → t ≤ a u + a v

/-- Definitional unfolding of `IsPAlmostCover`. -/
lemma isPAlmostCover_def (G : SimpleGraph V) (i j : V) (t : ℕ) (a : V → ℕ) :
    IsPAlmostCover G i j t a =
      (a i + a j = t - 1 ∧ ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ≠ s(i, j) → t ≤ a u + a v) :=
  (rfl)

/-- Characterization of `IsPAlmostCover`. -/
@[simp]
lemma isPAlmostCover_iff {G : SimpleGraph V} {i j : V} {t : ℕ} {a : V → ℕ} :
    IsPAlmostCover G i j t a ↔
      a i + a j = t - 1 ∧ ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ≠ s(i, j) → t ≤ a u + a v := by
  rw [isPAlmostCover_def]

/-- Symmetry of `IsPTightCover` in the endpoints of the edge `P = {i, j}`. -/
theorem isPTightCover_comm {G : SimpleGraph V} {i j : V} {t : ℕ} {a : V → ℕ} :
    IsPTightCover G i j t a ↔ IsPTightCover G j i t a := by
  simp [add_comm]

/-- Symmetry of `IsPAlmostCover` in the endpoints of the edge `P = {i, j}`. -/
theorem isPAlmostCover_comm {G : SimpleGraph V} {i j : V} {t : ℕ} {a : V → ℕ} :
    IsPAlmostCover G i j t a ↔ IsPAlmostCover G j i t a := by
  simp [add_comm, Sym2.eq_swap]

/-- Sum of a $P$-almost $t$-cover and a $P$-tight $s$-cover (for `t ≥ 1`) is a
$P$-almost $(t + s)$-cover. -/
theorem IsPAlmostCover.add_isPTightCover {G : SimpleGraph V} {i j : V} {t s : ℕ}
    (ht : 1 ≤ t) {a b : V → ℕ} (ha : IsPAlmostCover G i j t a) (hb : IsPTightCover G i j s b) :
    IsPAlmostCover G i j (t + s) (a + b) := by
  rw [isPAlmostCover_iff] at ha ⊢
  rw [isPTightCover_iff] at hb
  refine ⟨?_, fun u v hadj hne ↦ ?_⟩
  · simp only [Pi.add_apply]
    have h1 := ha.1
    have h2 := hb.2
    omega
  · simp only [Pi.add_apply]
    have h1 := ha.2 hadj hne
    have h2 := hb.1 hadj
    omega

/-- For any `i ≠ j` (in particular, any edge `G.Adj i j`), there exists a $P$-tight $t$-cover. -/
theorem exists_isPTightCover {G : SimpleGraph V} {i j : V} (hij : i ≠ j) (t : ℕ) :
    ∃ b : V → ℕ, IsPTightCover G i j t b := by
  classical
  refine ⟨fun v ↦ if v = j then 0 else t, isPTightCover_iff.mpr ⟨fun u v hadj ↦ ?_, ?_⟩⟩
  · by_cases hu : u = j
    · subst hu
      simp [hadj.ne.symm]
    · simp [hu]
  · simp [hij]

/-- For any `i ≠ j` and `t : ℕ`, there exists a $P$-almost $t$-cover. -/
theorem exists_isPAlmostCover {G : SimpleGraph V} {i j : V} (hij : i ≠ j) (t : ℕ) :
    ∃ a : V → ℕ, IsPAlmostCover G i j t a := by
  classical
  refine ⟨fun v ↦ if v = i then t - 1 else if v = j then 0 else t,
    isPAlmostCover_iff.mpr ⟨?_, fun u v hadj hne ↦ ?_⟩⟩
  · simp [hij.symm]
  · by_cases hui : u = i
    · subst hui
      have hvj : v ≠ j := fun hv ↦ hne (hv ▸ rfl)
      simp [hadj.ne.symm, hvj]
    · by_cases huj : u = j
      · subst huj
        have hvi : v ≠ i := fun hv ↦ hne (hv ▸ Sym2.eq_swap)
        simp [hij.symm, hvi, hadj.ne.symm]
      · simp [hui, huj]

/-- The minimum total weight $\gamma_{t, P}(G) = \min \{ |\mathbf{b}| \mid \mathbf{b}
\text{ is a } P\text{-tight } t\text{-cover of } G \}$. -/
noncomputable def gamma [Fintype V] (t : ℕ) (G : SimpleGraph V) (i j : V) : ℕ := by
  classical
  exact sInf { s : ℕ | ∃ b : V → ℕ, IsPTightCover G i j t b ∧ (∑ v : V, b v) = s }

/-- Definitional unfolding of `gamma`. -/
lemma gamma_def [Fintype V] (t : ℕ) (G : SimpleGraph V) (i j : V) :
    gamma t G i j =
      sInf { s : ℕ | ∃ b : V → ℕ, IsPTightCover G i j t b ∧ (∑ v : V, b v) = s } :=
  (rfl)

/-- `gamma t G i j` is symmetric in `i` and `j`. -/
theorem gamma_comm [Fintype V] (t : ℕ) (G : SimpleGraph V) (i j : V) :
    gamma t G i j = gamma t G j i := by
  rw [gamma_def, gamma_def]
  congr 1
  ext s
  simp only [isPTightCover_iff, add_comm]

/-- For any $P$-tight $t$-cover `b`, `gamma t G i j ≤ ∑ v, b v`. -/
theorem gamma_le_of_isPTightCover [Fintype V] {G : SimpleGraph V} {i j : V} {t : ℕ}
    {b : V → ℕ} (hb : IsPTightCover G i j t b) :
    gamma t G i j ≤ ∑ v : V, b v := by
  rw [gamma_def]
  exact Nat.sInf_le ⟨b, hb, rfl⟩

/-- Whenever `i ≠ j` (in particular for an edge `G.Adj i j`), `gamma t G i j` is achieved by a
$P$-tight $t$-cover. -/
theorem exists_isPTightCover_sum_eq_gamma [Fintype V] {G : SimpleGraph V} {i j : V}
    (hij : i ≠ j) (t : ℕ) :
    ∃ b : V → ℕ, IsPTightCover G i j t b ∧ (∑ v : V, b v) = gamma t G i j := by
  obtain ⟨b₀, hb₀⟩ := exists_isPTightCover (G := G) hij t
  have hne : { s : ℕ | ∃ b : V → ℕ, IsPTightCover G i j t b ∧ (∑ v : V, b v) = s }.Nonempty :=
    ⟨∑ v : V, b₀ v, b₀, hb₀, rfl⟩
  rw [gamma_def]
  exact Nat.sInf_mem hne

/-- An independent set `A` of `G` is **$P$-admissible** (for `P = {i, j}`) if `i ∈ A`, or
`j ∈ A`, or `{i, j} ∩ (A ∪ N_G(A)) = ∅`. -/
def IsPAdmissible (G : SimpleGraph V) (i j : V) (A : Set V) : Prop :=
  G.IsIndepSet A ∧ (i ∈ A ∨ j ∈ A ∨ (i ∉ A ∪ G.setNeighborSet A ∧ j ∉ A ∪ G.setNeighborSet A))

/-- Definitional unfolding of `IsPAdmissible`. -/
lemma isPAdmissible_def (G : SimpleGraph V) (i j : V) (A : Set V) :
    IsPAdmissible G i j A =
      (G.IsIndepSet A ∧
        (i ∈ A ∨ j ∈ A ∨ (i ∉ A ∪ G.setNeighborSet A ∧ j ∉ A ∪ G.setNeighborSet A))) :=
  (rfl)

/-- Characterization of `IsPAdmissible` using `Disjoint`. -/
lemma isPAdmissible_iff_disjoint (G : SimpleGraph V) (i j : V) (A : Set V) :
    IsPAdmissible G i j A ↔
      G.IsIndepSet A ∧ (i ∈ A ∨ j ∈ A ∨ Disjoint ({i, j} : Set V) (A ∪ G.setNeighborSet A)) := by
  rw [isPAdmissible_def]
  simp only [Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
    SimpleGraph.mem_setNeighborSet]
  refine and_congr_right fun _ ↦ or_congr_right <| or_congr_right ?_
  constructor
  · rintro ⟨hi, hj⟩ x (rfl | rfl) hx
    · exact hi hx
    · exact hj hx
  · intro h
    exact ⟨fun hx ↦ h (Or.inl rfl) hx, fun hx ↦ h (Or.inr rfl) hx⟩

end Covers

/-! ### 4. Open Question on Ordinary Powers of Cover Ideals of Bipartite Graphs -/

section OpenQuestion

/-- Open question (`vNumberSymbolic.tex:547-548`): for a finite bipartite graph `G ≠ ⊥`
(standing no-isolated-vertices assumption on a nonempty finite vertex set), is the global
$v$-number $v(J(G)^t)$ of ordinary powers of its cover ideal a linear function of $t$ for all
$t \ge 1$? -/
def BipartiteOrdinaryPowerVNumberLinearQuestion {V k : Type*} [Field k]
    (G : SimpleGraph V) : Prop :=
  Finite V → G.IsBipartite → G ≠ ⊥ →
    ∃ a b : ℤ, ∀ t : ℕ, 1 ≤ t →
      ∃ m : ℕ, vNumber (G.coverIdeal k ^ t) = m ∧ (m : ℤ) = a * t + b

/-- Definitional unfolding of `BipartiteOrdinaryPowerVNumberLinearQuestion`. -/
lemma bipartiteOrdinaryPowerVNumberLinearQuestion_def {V k : Type*} [Field k]
    (G : SimpleGraph V) :
    BipartiteOrdinaryPowerVNumberLinearQuestion (k := k) G =
      (Finite V → G.IsBipartite → G ≠ ⊥ →
        ∃ a b : ℤ, ∀ t : ℕ, 1 ≤ t →
          ∃ m : ℕ, vNumber (G.coverIdeal k ^ t) = m ∧ (m : ℤ) = a * t + b) :=
  (rfl)

end OpenQuestion

end Papers.arxiv_2608_15268

end
