module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, "Data
   Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
   Profiles", arXiv:2609.10989 (v1), https://arxiv.org/abs/2609.10989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import PaperLib.InformationTheory.Coding.BSymbol
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Preliminaries for Function-Correcting Symbol-Pair Codes with Data Protection

This module formalizes Section 2 (`\label{sec:prelim}`) of Anamika Singh and Abhay Kumar Singh,
*"Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
Profiles"* (`arXiv:2609.10989v1`):

1. **Symbol-pair metric and codes**: `symbolPairVec`, `symbolPairDist`, `symbolPairWeight`
   bridged identically to `TauCeti.bSymbolDist 2` and `TauCeti.bSymbolWeight 2`, `symbolPairRep`,
   `minPairDist` (bridged to `TauCeti.bSymbolMinDist 2`), linear minimum pair-weight
   characterization, and error detection/correction capabilities (`pairError_detectable`,
   `pairError_unique_decoding`).
2. **Concatenation inequalities**: exact sliding-window decomposition for `Fin.append` yielding
   the concatenation sandwich (`bSymbolDist_append_le`, `le_bSymbolDist_append_add_one`), prefix
   monotonicity (`bSymbolDist_le_bSymbolDist_append`), and the junction inequality when endpoint
   symbols differ (`bSymbolDist_add_le_bSymbolDist_append_of_ends_ne`).
3. **Systematic encodings, FCSPCs, PDRMs, and $D_p$-codes**: `IsSystematicEncoding`, `IsFCSPC`,
   `IsFCC`, pair-distance requirement matrices `pdrm1` and `pdrm2`, irregular-pair-distance
   predicates `IsPairMatrixCode`, `IsPairDistCode`, `IsHammingDistCode`, and minimal code lengths
   `minLengthPairMatrix` ($N_p(D)$), `minLengthPairConst` ($N_p(M, D)$), and
   `minLengthHammingConst` ($N_H(M, D)$) with unconditional attainment guarantees.
4. **Cayley graph connectivity and components**: coset decomposition of disconnected Cayley
   graphs, component cardinalities and component counts, and the Hamming $\alpha$-distance graph
   isomorphism `hammingAlphaGraph_iso_addCayley`.

## Main declarations

* `Papers.«arxiv-2609.10989».symbolPairVec`, `Papers.«arxiv-2609.10989».symbolPairDist`,
  `Papers.«arxiv-2609.10989».symbolPairWeight`, `Papers.«arxiv-2609.10989».symbolPairRep`,
  `Papers.«arxiv-2609.10989».minPairDist`, `Papers.«arxiv-2609.10989».linear_minPairDist_eq_sInf`,
  `Papers.«arxiv-2609.10989».pairError_detectable`,
  `Papers.«arxiv-2609.10989».pairError_unique_decoding`.
* `Papers.«arxiv-2609.10989».bSymbolDist_append_le`,
  `Papers.«arxiv-2609.10989».le_bSymbolDist_append_add_one`,
  `Papers.«arxiv-2609.10989».bSymbolDist_le_bSymbolDist_append`,
  `Papers.«arxiv-2609.10989».bSymbolDist_add_le_bSymbolDist_append_of_ends_ne`.
* `Papers.«arxiv-2609.10989».IsSystematicEncoding`, `Papers.«arxiv-2609.10989».IsFCSPC`,
  `Papers.«arxiv-2609.10989».IsFCC`, `Papers.«arxiv-2609.10989».pdrm1`,
  `Papers.«arxiv-2609.10989».pdrm2`, `Papers.«arxiv-2609.10989».IsPairMatrixCode`,
  `Papers.«arxiv-2609.10989».IsPairDistCode`, `Papers.«arxiv-2609.10989».IsHammingDistCode`,
  `Papers.«arxiv-2609.10989».minLengthPairMatrix`,
  `Papers.«arxiv-2609.10989».minLengthPairConst`,
  `Papers.«arxiv-2609.10989».minLengthHammingConst`.
* `Papers.«arxiv-2609.10989».addCayley_not_connected_and_components_eq_cosets`,
  `Papers.«arxiv-2609.10989».card_connectedComponent_addCayley`,
  `Papers.«arxiv-2609.10989».natCard_connectedComponent_addCayley`,
  `Papers.«arxiv-2609.10989».hammingAlphaGraph`,
  `Papers.«arxiv-2609.10989».hammingAlphaGraph_iso_addCayley`.

## Source correspondence

* `\label{def:sym-pair}`: `symbolPairVec`, `symbolPairDist`, `symbolPairWeight`.
* `\label{def:pair_code}`, `\label{def:min_pair_dist}`: `symbolPairRep`, `minPairDist`,
  `linear_minPairDist_eq_sInf`.
* `\label{lem:pair_correction}`: `pairError_detectable`, `pairError_unique_decoding`.
* `\label{lem:symbol-pair-ineq}`: `bSymbolDist_append_le`, `le_bSymbolDist_append_add_one`.
* `\label{lem:monotone}`: `bSymbolDist_le_bSymbolDist_append`.
* `\label{lem:junction}`: `bSymbolDist_add_le_bSymbolDist_append_of_ends_ne`.
* `\label{def:FCSPC}`, `\label{def:FCC}`: `IsSystematicEncoding`, `IsFCSPC`, `IsFCC`.
* `\label{def:PDRM}`: `pdrm1`, `pdrm2`.
* `\label{def:Dp-code}`: `IsPairMatrixCode`, `IsPairDistCode`, `minLengthPairMatrix`,
  `minLengthPairConst`, `minLengthHammingConst`.
* `\label{def:cayley}`, `\label{prop:cayley-connectivity}`, `\label{cor:cayley-components}`:
  `addCayley_not_connected_and_components_eq_cosets`, `card_connectedComponent_addCayley`,
  `natCard_connectedComponent_addCayley`.
* `\label{lem:cayley-hamming}`: `hammingAlphaGraph`, `hammingAlphaGraph_iso_addCayley`.
-/

@[expose] public section

namespace Papers.arxiv_2609_10989

open TauCeti Finset

/-! ### 1. Symbol-Pair Metric and Codes -/

section SymbolPairMetric

/-- The cyclic symbol-pair vector `π(x) : Fin n → α × α` of a word `x : Fin n → α`. -/
def symbolPairVec {n : ℕ} {α : Type*} (x : Fin n → α) : Fin n → α × α :=
  fun i ↦ (x i, x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩)

/-- Definitional expansion of `symbolPairVec`. -/
theorem symbolPairVec_def {n : ℕ} {α : Type*} (x : Fin n → α) :
    symbolPairVec x = fun i ↦ (x i, x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩) := rfl

/-- Coordinate evaluation of `symbolPairVec`. -/
@[simp, grind =]
theorem symbolPairVec_apply {n : ℕ} {α : Type*} (x : Fin n → α) (i : Fin n) :
    symbolPairVec x i = (x i, x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩) := rfl

/-- The symbol-pair distance `d_p(x, y)` between two words `x, y : Fin n → α`. -/
def symbolPairDist {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) : ℕ :=
  hammingDist (symbolPairVec x) (symbolPairVec y)

/-- The symbol-pair weight `w_p(y)` of a word `y : Fin n → α`. -/
def symbolPairWeight {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (y : Fin n → α) : ℕ :=
  hammingNorm (symbolPairVec y)

/-- `symbolPairDist` coincides identically with `TauCeti.bSymbolDist 2`. -/
@[simp, grind =]
theorem symbolPairDist_eq_bSymbolDist {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    symbolPairDist x y = bSymbolDist 2 x y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [symbolPairDist, bSymbolDist_def, hammingDist]
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hcomp : hammingDist (fun i ↦ (bSymbolRead 2 n x i 0, bSymbolRead 2 n x i 1))
        (fun i ↦ (bSymbolRead 2 n y i 0, bSymbolRead 2 n y i 1)) =
        hammingDist (bSymbolRead 2 n x) (bSymbolRead 2 n y) :=
      hammingDist_comp (x := bSymbolRead 2 n x) (y := bSymbolRead 2 n y)
        (fun _ (p : Fin 2 → α) ↦ (p 0, p 1))
        fun _ p q h ↦ funext fun j ↦ by
          fin_cases j
          · exact congrArg Prod.fst h
          · exact congrArg Prod.snd h
    have hsx : symbolPairVec x = fun i ↦ (bSymbolRead 2 n x i 0, bSymbolRead 2 n x i 1) := by
      ext i
      · rfl
      · dsimp only
        rw [bSymbolRead_apply_val]
        rfl
    have hsy : symbolPairVec y = fun i ↦ (bSymbolRead 2 n y i 0, bSymbolRead 2 n y i 1) := by
      ext i
      · rfl
      · dsimp only
        rw [bSymbolRead_apply_val]
        rfl
    rw [symbolPairDist, bSymbolDist_def, hsx, hsy]
    exact hcomp

/-- `symbolPairWeight` coincides identically with `TauCeti.bSymbolWeight 2`. -/
@[simp, grind =]
theorem symbolPairWeight_eq_bSymbolWeight {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (y : Fin n → α) :
    symbolPairWeight y = bSymbolWeight 2 y := by
  have h0 : symbolPairVec (0 : Fin n → α) = 0 := rfl
  rw [symbolPairWeight, ← hammingDist_zero_left, ← h0, ← symbolPairDist,
    symbolPairDist_eq_bSymbolDist, bSymbolDist_zero_left]

/-- The symbol-pair representation `π(C) ⊆ Fin n → α × α` of a code `C : Set (Fin n → α)`. -/
def symbolPairRep {n : ℕ} {α : Type*} (C : Set (Fin n → α)) : Set (Fin n → α × α) :=
  symbolPairVec '' C

/-- Definitional expansion of `symbolPairRep`. -/
theorem symbolPairRep_def {n : ℕ} {α : Type*} (C : Set (Fin n → α)) :
    symbolPairRep C = symbolPairVec '' C := rfl

/-- Membership in `symbolPairRep`. -/
@[simp, grind =]
theorem mem_symbolPairRep {n : ℕ} {α : Type*} {C : Set (Fin n → α)}
    {z : Fin n → α × α} :
    z ∈ symbolPairRep C ↔ ∃ x ∈ C, symbolPairVec x = z := Iff.rfl

/-- The minimum symbol-pair distance `d_p(C)` of a code `C : Set (Fin n → α)`. -/
noncomputable def minPairDist {n : ℕ} {α : Type*} [DecidableEq α] (C : Set (Fin n → α)) : ℕ :=
  bSymbolMinDist 2 C

/-- `minPairDist` equals `TauCeti.bSymbolMinDist 2`. -/
@[simp, grind =]
theorem minPairDist_eq_bSymbolMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Set (Fin n → α)) :
    minPairDist C = bSymbolMinDist 2 C := rfl

/-- For a linear code `C`, `bSymbolMinDist 2 C` equals the minimum symbol-pair weight of a
nonzero codeword in `C`. -/
theorem linear_minPairDist_eq_sInf {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) :
    bSymbolMinDist 2 (C : Set (Fin n → F)) =
      sInf {w | ∃ x ∈ C, x ≠ 0 ∧ bSymbolWeight 2 x = w} := by
  rw [bSymbolMinDist_def]
  congr 1
  ext w
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy, ?_⟩
    rw [bSymbolDist_eq_bSymbolWeight_sub]
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨x, hx, 0, C.zero_mem, hx0, by simp⟩

/-- **Error detection** for symbol-pair codes: in a code `C`, any nonzero error `e` of
symbol-pair weight at most `bSymbolMinDist 2 C - 1` produces a word `c + e ∉ C`. -/
theorem pairError_detectable {n : ℕ} {α : Type*} [AddCommGroup α] [DecidableEq α]
    {C : Set (Fin n → α)} {c e : Fin n → α} (hc : c ∈ C) (he0 : e ≠ 0)
    (hew : bSymbolWeight 2 e ≤ bSymbolMinDist 2 C - 1) :
    c + e ∉ C := by
  intro hce
  have hle : bSymbolMinDist 2 C ≤ bSymbolWeight 2 e := by
    have h := bSymbolMinDist_le (b := 2) hce hc (by simp [he0])
    simpa [bSymbolDist_eq_bSymbolWeight_sub] using h
  have hpos : 0 < bSymbolMinDist 2 C :=
    (bSymbolMinDist_pos_iff (by omega)).mpr ⟨c + e, hce, c, hc, by simp [he0]⟩
  omega

/-- **Unique error correction** for symbol-pair codes: if `c₁, c₂ ∈ C` both lie within
symbol-pair distance `(bSymbolMinDist 2 C - 1) / 2` of `y`, then `c₁ = c₂`. -/
theorem pairError_unique_decoding {n : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin n → α)} {c₁ c₂ y : Fin n → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : bSymbolDist 2 c₁ y ≤ (bSymbolMinDist 2 C - 1) / 2)
    (h₂ : bSymbolDist 2 c₂ y ≤ (bSymbolMinDist 2 C - 1) / 2) :
    c₁ = c₂ := by
  by_contra hne
  have hpos : 0 < bSymbolMinDist 2 C :=
    (bSymbolMinDist_pos_iff (by omega)).mpr ⟨c₁, hc₁, c₂, hc₂, hne⟩
  have hmin : bSymbolMinDist 2 C ≤ bSymbolDist 2 c₁ c₂ := bSymbolMinDist_le hc₁ hc₂ hne
  have htri : bSymbolDist 2 c₁ c₂ ≤ bSymbolDist 2 c₁ y + bSymbolDist 2 y c₂ :=
    bSymbolDist_triangle 2 c₁ y c₂
  rw [bSymbolDist_comm 2 c₂ y] at h₂
  omega

end SymbolPairMetric

/-! ### 2. Concatenation Inequalities for Symbol-Pair Distance -/

section Concatenation

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private lemma bSymbolDist_two_eq_sum {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    bSymbolDist 2 x y = ∑ i : Fin n,
      b2n (decide (x i ≠ y i) ||
        decide (x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ ≠
          y ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bSymbolDist_def, hammingDist]
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    rw [bSymbolDist_def, hammingDist, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : bSymbolRead 2 n x i ≠ bSymbolRead 2 n y i ↔
        x i ≠ y i ∨ x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ ≠
          y ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := by
      refine ⟨fun h ↦ ?_, ?_⟩
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        fin_cases j
        · rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hj
          exact Or.inl (by simpa [Nat.mod_eq_of_lt i.2] using hj)
        · rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hj
          exact Or.inr hj
      · rintro (h | h) heq
        · have hj0 := congrFun heq 0
          rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hj0
          exact h (by simpa [Nat.mod_eq_of_lt i.2] using hj0)
        · have hj1 := congrFun heq 1
          rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hj1
          exact h hj1
    dsimp only [b2n]
    by_cases h1 : x i = y i <;> by_cases h2 :
        x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ = y ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
    · have hf : ¬(bSymbolRead 2 n x i ≠ bSymbolRead 2 n y i) := fun h ↦ by
        rcases hne.mp h with ha | hb <;> contradiction
      simp [hf, h1, h2]
    · have ht : bSymbolRead 2 n x i ≠ bSymbolRead 2 n y i := hne.mpr (Or.inr h2)
      simp [ht, h1, h2]
    · have ht : bSymbolRead 2 n x i ≠ bSymbolRead 2 n y i := hne.mpr (Or.inl h1)
      simp [ht, h1, h2]
    · have ht : bSymbolRead 2 n x i ≠ bSymbolRead 2 n y i := hne.mpr (Or.inl h1)
      simp [ht, h1, h2]

private lemma sum_fin_split {m : ℕ} (f : Fin m → ℕ) (a : Fin m) :
    ∑ i : Fin m, f i = (∑ i : Fin m, if i = a then 0 else f i) + f a := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ if i = a then 0 else f i)
    (Finset.mem_univ a)
  have h3 : ∑ i ∈ Finset.univ.erase a, (if i = a then 0 else f i) =
      ∑ i ∈ Finset.univ.erase a, f i :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd heq (Finset.mem_erase.mp hi).1
  simp only [↓reduceIte, zero_add] at h2
  omega

private lemma bSymbolDist_append_decomp {m r : ℕ} (hm : 0 < m) (hr : 0 < r) {α : Type*}
    [DecidableEq α] (u₁ v₁ : Fin m → α) (u₂ v₂ : Fin r → α) :
    ∃ (I₁ I₂ : ℕ) (p q s t : Bool),
      p = decide (u₁ ⟨0, hm⟩ ≠ v₁ ⟨0, hm⟩) ∧
      q = decide (u₁ ⟨m - 1, Nat.sub_lt hm one_pos⟩ ≠
        v₁ ⟨m - 1, Nat.sub_lt hm one_pos⟩) ∧
      s = decide (u₂ ⟨0, hr⟩ ≠ v₂ ⟨0, hr⟩) ∧
      t = decide (u₂ ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠
        v₂ ⟨r - 1, Nat.sub_lt hr one_pos⟩) ∧
      bSymbolDist 2 u₁ v₁ = I₁ + b2n (q || p) ∧
      bSymbolDist 2 u₂ v₂ = I₂ + b2n (t || s) ∧
      bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) =
        I₁ + I₂ + b2n (q || s) + b2n (t || p) := by
  let last₁ : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  let last₂ : Fin r := ⟨r - 1, Nat.sub_lt hr one_pos⟩
  let p := decide (u₁ ⟨0, hm⟩ ≠ v₁ ⟨0, hm⟩)
  let q := decide (u₁ last₁ ≠ v₁ last₁)
  let s := decide (u₂ ⟨0, hr⟩ ≠ v₂ ⟨0, hr⟩)
  let t := decide (u₂ last₂ ≠ v₂ last₂)
  let I₁ := ∑ i : Fin m, if i = last₁ then 0 else
    b2n (decide (u₁ i ≠ v₁ i) ||
      decide (u₁ ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ ≠
        v₁ ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩))
  let I₂ := ∑ j : Fin r, if j = last₂ then 0 else
    b2n (decide (u₂ j ≠ v₂ j) ||
      decide (u₂ ⟨(j.1 + 1) % r, Nat.mod_lt _ j.pos⟩ ≠
        v₂ ⟨(j.1 + 1) % r, Nat.mod_lt _ j.pos⟩))
  refine ⟨I₁, I₂, p, q, s, t, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [bSymbolDist_two_eq_sum, sum_fin_split _ last₁]
    refine congrArg (I₁ + ·) ?_
    have hmod : (⟨(last₁.1 + 1) % m, Nat.mod_lt _ last₁.pos⟩ : Fin m) = ⟨0, hm⟩ := by
      ext; dsimp [last₁]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [hmod]
  · rw [bSymbolDist_two_eq_sum, sum_fin_split _ last₂]
    refine congrArg (I₂ + ·) ?_
    have hmod : (⟨(last₂.1 + 1) % r, Nat.mod_lt _ last₂.pos⟩ : Fin r) = ⟨0, hr⟩ := by
      ext; dsimp [last₂]; rw [show r - 1 + 1 = r by omega, Nat.mod_self]
    rw [hmod]
  · rw [bSymbolDist_two_eq_sum, Fin.sum_univ_add]
    have hleft : (∑ i : Fin m,
        b2n (decide (Fin.append u₁ u₂ (Fin.castAdd r i) ≠
            Fin.append v₁ v₂ (Fin.castAdd r i)) ||
          decide (Fin.append u₁ u₂
              ⟨((Fin.castAdd r i).1 + 1) % (m + r), Nat.mod_lt _ (Fin.castAdd r i).pos⟩ ≠
            Fin.append v₁ v₂
              ⟨((Fin.castAdd r i).1 + 1) % (m + r), Nat.mod_lt _ (Fin.castAdd r i).pos⟩))) =
        I₁ + b2n (q || s) := by
      have hcongr : ∀ i : Fin m,
          b2n (decide (Fin.append u₁ u₂ (Fin.castAdd r i) ≠
              Fin.append v₁ v₂ (Fin.castAdd r i)) ||
            decide (Fin.append u₁ u₂
                ⟨((Fin.castAdd r i).1 + 1) % (m + r), Nat.mod_lt _ (Fin.castAdd r i).pos⟩ ≠
              Fin.append v₁ v₂
                ⟨((Fin.castAdd r i).1 + 1) % (m + r), Nat.mod_lt _ (Fin.castAdd r i).pos⟩)) =
          if i = last₁ then b2n (q || s) else
            b2n (decide (u₁ i ≠ v₁ i) ||
              decide (u₁ ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ ≠
                v₁ ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩)) := by
        intro i
        rw [Fin.append_left, Fin.append_left]
        by_cases hi : i = last₁
        · subst hi
          have hidx : (⟨((Fin.castAdd r last₁).1 + 1) % (m + r),
              Nat.mod_lt _ (Fin.castAdd r last₁).pos⟩ : Fin (m + r)) =
              Fin.natAdd m ⟨0, hr⟩ := by
            ext
            change (last₁.1 + 1) % (m + r) = m + 0
            dsimp [last₁]
            rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hidx, Fin.append_right, Fin.append_right]
          simp [q, s]
        · have him : i.1 + 1 < m := by
            have : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext h)
            omega
          have hidx1 : (⟨((Fin.castAdd r i).1 + 1) % (m + r),
              Nat.mod_lt _ (Fin.castAdd r i).pos⟩ : Fin (m + r)) =
              Fin.castAdd r ⟨i.1 + 1, him⟩ := by
            ext; simp [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m + r)]
          have hidx2 : (⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ : Fin m) = ⟨i.1 + 1, him⟩ := by
            ext; simp [Nat.mod_eq_of_lt him]
          rw [hidx1, hidx2, Fin.append_left, Fin.append_left]
          simp [hi]
      rw [Finset.sum_congr rfl fun i _ ↦ hcongr i, sum_fin_split _ last₁]
      simp only [↓reduceIte]
      refine congrArg (· + b2n (q || s)) (Finset.sum_congr rfl fun i _ ↦ ?_)
      split_ifs <;> rfl
    have hright : (∑ j : Fin r,
        b2n (decide (Fin.append u₁ u₂ (Fin.natAdd m j) ≠
            Fin.append v₁ v₂ (Fin.natAdd m j)) ||
          decide (Fin.append u₁ u₂
              ⟨((Fin.natAdd m j).1 + 1) % (m + r), Nat.mod_lt _ (Fin.natAdd m j).pos⟩ ≠
            Fin.append v₁ v₂
              ⟨((Fin.natAdd m j).1 + 1) % (m + r), Nat.mod_lt _ (Fin.natAdd m j).pos⟩))) =
        I₂ + b2n (t || p) := by
      have hcongr : ∀ j : Fin r,
          b2n (decide (Fin.append u₁ u₂ (Fin.natAdd m j) ≠
              Fin.append v₁ v₂ (Fin.natAdd m j)) ||
            decide (Fin.append u₁ u₂
                ⟨((Fin.natAdd m j).1 + 1) % (m + r), Nat.mod_lt _ (Fin.natAdd m j).pos⟩ ≠
              Fin.append v₁ v₂
                ⟨((Fin.natAdd m j).1 + 1) % (m + r), Nat.mod_lt _ (Fin.natAdd m j).pos⟩)) =
          if j = last₂ then b2n (t || p) else
            b2n (decide (u₂ j ≠ v₂ j) ||
              decide (u₂ ⟨(j.1 + 1) % r, Nat.mod_lt _ j.pos⟩ ≠
                v₂ ⟨(j.1 + 1) % r, Nat.mod_lt _ j.pos⟩)) := by
        intro j
        rw [Fin.append_right, Fin.append_right]
        by_cases hj : j = last₂
        · subst hj
          have hidx : (⟨((Fin.natAdd m last₂).1 + 1) % (m + r),
              Nat.mod_lt _ (Fin.natAdd m last₂).pos⟩ : Fin (m + r)) =
              Fin.castAdd r ⟨0, hm⟩ := by
            ext; simp [last₂, show m + (r - 1) + 1 = m + r by omega]
          rw [hidx, Fin.append_left, Fin.append_left]
          simp [p, t]
        · have hjr : j.1 + 1 < r := by
            have : j.1 ≠ r - 1 := fun h ↦ hj (Fin.ext h)
            omega
          have hidx1 : (⟨((Fin.natAdd m j).1 + 1) % (m + r),
              Nat.mod_lt _ (Fin.natAdd m j).pos⟩ : Fin (m + r)) =
              Fin.natAdd m ⟨j.1 + 1, hjr⟩ := by
            ext
            change (m + j.1 + 1) % (m + r) = m + (j.1 + 1)
            rw [Nat.add_assoc, Nat.mod_eq_of_lt (by omega)]
          have hidx2 : (⟨(j.1 + 1) % r, Nat.mod_lt _ j.pos⟩ : Fin r) = ⟨j.1 + 1, hjr⟩ := by
            ext; simp [Nat.mod_eq_of_lt hjr]
          rw [hidx1, hidx2, Fin.append_right, Fin.append_right]
          simp [hj]
      rw [Finset.sum_congr rfl fun j _ ↦ hcongr j, sum_fin_split _ last₂]
      simp only [↓reduceIte]
      refine congrArg (· + b2n (t || p)) (Finset.sum_congr rfl fun j _ ↦ ?_)
      split_ifs <;> rfl
    rw [hleft, hright]
    omega

private lemma bSymbolDist_append_zero_right {m : ℕ} {α : Type*} [DecidableEq α]
    (u₁ v₁ : Fin m → α) (u₂ v₂ : Fin 0 → α) :
    bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) = bSymbolDist 2 u₁ v₁ := by
  have hu : Fin.append u₁ u₂ = u₁ ∘ ⇑(finCongr (Nat.add_zero m)).symm := by
    ext i
    have hi : i = Fin.castAdd 0 ⟨i.1, i.2.trans_eq (Nat.add_zero m)⟩ := Fin.ext rfl
    conv_lhs => rw [hi, Fin.append_left]
    rfl
  have hv : Fin.append v₁ v₂ = v₁ ∘ ⇑(finCongr (Nat.add_zero m)).symm := by
    ext i
    have hi : i = Fin.castAdd 0 ⟨i.1, i.2.trans_eq (Nat.add_zero m)⟩ := Fin.ext rfl
    conv_lhs => rw [hi, Fin.append_left]
    rfl
  rw [hu, hv, bSymbolDist_def, bSymbolDist_def]
  have hr : ∀ x : Fin m → α,
      bSymbolRead 2 (m + 0) (x ∘ ⇑(finCongr (Nat.add_zero m)).symm) =
        fun i ↦ bSymbolRead 2 m x ((finCongr (Nat.add_zero m)).symm i) := by
    intro x
    ext i j
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Fin.elim0 i
    · have : NeZero (m + 0) := ⟨by omega⟩
      have : NeZero m := ⟨by omega⟩
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val]
      congr 1
  rw [hr u₁, hr v₁]
  exact Equiv.hammingDist_comp (finCongr (Nat.add_zero m)).symm
    (bSymbolRead 2 m u₁) (bSymbolRead 2 m v₁)

private lemma bSymbolDist_append_zero_left {r : ℕ} {α : Type*} [DecidableEq α]
    (u₁ v₁ : Fin 0 → α) (u₂ v₂ : Fin r → α) :
    bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) = bSymbolDist 2 u₂ v₂ := by
  have hu : Fin.append u₁ u₂ = u₂ ∘ ⇑(finCongr (Nat.zero_add r)) := by
    ext i
    have hi : i = Fin.natAdd 0 ⟨i.1, i.2.trans_eq (Nat.zero_add r)⟩ := Fin.ext (by simp)
    conv_lhs => rw [hi, Fin.append_right]
    rfl
  have hv : Fin.append v₁ v₂ = v₂ ∘ ⇑(finCongr (Nat.zero_add r)) := by
    ext i
    have hi : i = Fin.natAdd 0 ⟨i.1, i.2.trans_eq (Nat.zero_add r)⟩ := Fin.ext (by simp)
    conv_lhs => rw [hi, Fin.append_right]
    rfl
  rw [hu, hv, bSymbolDist_def, bSymbolDist_def]
  have hr : ∀ x : Fin r → α,
      bSymbolRead 2 (0 + r) (x ∘ ⇑(finCongr (Nat.zero_add r))) =
        fun i ↦ bSymbolRead 2 r x (finCongr (Nat.zero_add r) i) := by
    intro x
    ext i j
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact Fin.elim0 i
    · have : NeZero (0 + r) := ⟨by omega⟩
      have : NeZero r := ⟨by omega⟩
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val]
      have hidx : (⟨(i.1 + j.1) % (0 + r), Nat.mod_lt _ (NeZero.pos (0 + r))⟩ : Fin (0 + r)) =
          (finCongr (Nat.zero_add r)).symm
            ⟨((finCongr (Nat.zero_add r) i).1 + j.1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ :=
        Fin.ext (by simp)
      rw [hidx]
      rfl
  rw [hr u₂, hr v₂]
  exact Equiv.hammingDist_comp (finCongr (Nat.zero_add r))
    (bSymbolRead 2 r u₂) (bSymbolRead 2 r v₂)

private lemma bool_ineq_upper (p q s t : Bool) :
    b2n (q || s) + b2n (t || p) ≤ b2n (q || p) + b2n (t || s) + 1 := by
  cases p <;> cases q <;> cases s <;> cases t <;> decide

private lemma bool_ineq_lower (p q s t : Bool) :
    b2n (q || p) + b2n (t || s) ≤ b2n (q || s) + b2n (t || p) + 1 := by
  cases p <;> cases q <;> cases s <;> cases t <;> decide

private lemma bool_ineq_mono (p q s t : Bool) :
    b2n (q || p) ≤ b2n (q || s) + b2n (t || p) := by
  cases p <;> cases q <;> cases s <;> cases t <;> decide

private lemma bool_ineq_junction (p q : Bool) :
    b2n (q || p) + b2n (true || true) ≤ b2n (q || true) + b2n (true || p) := by
  cases p <;> cases q <;> decide

/-- **Concatenation upper bound**: for all `u₁, v₁ : Fin m → α` and `u₂, v₂ : Fin r → α`,
`bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≤
  bSymbolDist 2 u₁ v₁ + bSymbolDist 2 u₂ v₂ + 1`. -/
theorem bSymbolDist_append_le {m r : ℕ} {α : Type*} [DecidableEq α]
    (u₁ v₁ : Fin m → α) (u₂ v₂ : Fin r → α) :
    bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≤
      bSymbolDist 2 u₁ v₁ + bSymbolDist 2 u₂ v₂ + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [bSymbolDist_append_zero_left]
    have h0 : bSymbolDist 2 u₁ v₁ = 0 := by simpa using bSymbolDist_le 2 u₁ v₁
    omega
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [bSymbolDist_append_zero_right]; omega
    · obtain ⟨I₁, I₂, p, q, s, t, -, -, -, -, h1, h2, ha⟩ :=
        bSymbolDist_append_decomp hm hr u₁ v₁ u₂ v₂
      have hb := bool_ineq_upper p q s t
      omega

/-- **Concatenation lower bound**: for all `u₁, v₁ : Fin m → α` and `u₂, v₂ : Fin r → α`,
`bSymbolDist 2 u₁ v₁ + bSymbolDist 2 u₂ v₂ - 1 ≤
  bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂)`. -/
theorem le_bSymbolDist_append_add_one {m r : ℕ} {α : Type*} [DecidableEq α]
    (u₁ v₁ : Fin m → α) (u₂ v₂ : Fin r → α) :
    bSymbolDist 2 u₁ v₁ + bSymbolDist 2 u₂ v₂ ≤
      bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [bSymbolDist_append_zero_left]
    have h0 : bSymbolDist 2 u₁ v₁ = 0 := by simpa using bSymbolDist_le 2 u₁ v₁
    omega
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [bSymbolDist_append_zero_right]
      have h0 : bSymbolDist 2 u₂ v₂ = 0 := by simpa using bSymbolDist_le 2 u₂ v₂
      omega
    · obtain ⟨I₁, I₂, p, q, s, t, -, -, -, -, h1, h2, ha⟩ :=
        bSymbolDist_append_decomp hm hr u₁ v₁ u₂ v₂
      have hb := bool_ineq_lower p q s t
      omega

/-- **Prefix monotonicity** of symbol-pair distance under `Fin.append`: for `1 ≤ m` and any
`r : ℕ`, `bSymbolDist 2 u₁ v₁ ≤ bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂)`. -/
theorem bSymbolDist_le_bSymbolDist_append {m r : ℕ} (hm : 1 ≤ m) {α : Type*} [DecidableEq α]
    (u₁ v₁ : Fin m → α) (u₂ v₂ : Fin r → α) :
    bSymbolDist 2 u₁ v₁ ≤ bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [bSymbolDist_append_zero_right]
  · obtain ⟨I₁, I₂, p, q, s, t, -, -, -, -, h1, -, ha⟩ :=
      bSymbolDist_append_decomp hm hr u₁ v₁ u₂ v₂
    have hb := bool_ineq_mono p q s t
    omega

/-- **Junction inequality**: if `1 ≤ L` and `u₂, v₂ : Fin L → α` differ at both endpoints
(`u₂ 0 ≠ v₂ 0` and `u₂ ⟨L - 1, _⟩ ≠ v₂ ⟨L - 1, _⟩`), then no unit is lost at the boundary:
`bSymbolDist 2 u₁ v₁ + bSymbolDist 2 u₂ v₂ ≤
  bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂)`. -/
theorem bSymbolDist_add_le_bSymbolDist_append_of_ends_ne {m L : ℕ} (hL : 1 ≤ L)
    {α : Type*} [DecidableEq α] (u₁ v₁ : Fin m → α) (u₂ v₂ : Fin L → α)
    (h0 : u₂ ⟨0, hL⟩ ≠ v₂ ⟨0, hL⟩)
    (h1 : u₂ ⟨L - 1, Nat.sub_lt hL one_pos⟩ ≠ v₂ ⟨L - 1, Nat.sub_lt hL one_pos⟩) :
    bSymbolDist 2 u₁ v₁ + bSymbolDist 2 u₂ v₂ ≤
      bSymbolDist 2 (Fin.append u₁ u₂) (Fin.append v₁ v₂) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [bSymbolDist_append_zero_left]
    have hzero : bSymbolDist 2 u₁ v₁ = 0 := by simpa using bSymbolDist_le 2 u₁ v₁
    omega
  · obtain ⟨I₁, I₂, p, q, s, t, -, -, hs, ht, ha, hb, happ⟩ :=
      bSymbolDist_append_decomp hm hL u₁ v₁ u₂ v₂
    have hst : s = true := hs.trans (decide_eq_true h0)
    have htt : t = true := ht.trans (decide_eq_true h1)
    rw [hst, htt] at hb happ
    have hj := bool_ineq_junction p q
    omega

end Concatenation

/-! ### 3. Systematic Encodings, FCSPCs, PDRMs, and $D_p$-Codes -/

section EncodingsAndMatrices

/-- A map `enc : (Fin k → F) → (Fin (k + r) → F)` is a systematic encoding if the first `k`
coordinates of `enc x` reproduce `x` identically. -/
def IsSystematicEncoding {k r : ℕ} {F : Type*}
    (enc : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  ∀ x (i : Fin k), enc x (Fin.castAdd r i) = x i

/-- Definitional expansion of `IsSystematicEncoding`. -/
theorem isSystematicEncoding_def {k r : ℕ} {F : Type*}
    (enc : (Fin k → F) → (Fin (k + r) → F)) :
    IsSystematicEncoding enc = ∀ x (i : Fin k), enc x (Fin.castAdd r i) = x i := rfl

/-- Equivalence characterization of `IsSystematicEncoding`. -/
@[simp, grind =]
theorem isSystematicEncoding_iff {k r : ℕ} {F : Type*}
    {enc : (Fin k → F) → (Fin (k + r) → F)} :
    IsSystematicEncoding enc ↔ ∀ x (i : Fin k), enc x (Fin.castAdd r i) = x i := Iff.rfl

/-- Every systematic encoding is injective. -/
theorem IsSystematicEncoding.injective {k r : ℕ} {F : Type*}
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : IsSystematicEncoding enc) :
    Function.Injective enc := by
  intro x y hxy
  ext i
  have hx := henc x i
  have hy := henc y i
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- A systematic encoding factors as `x ↦ Fin.append x (parity x)`. -/
theorem isSystematicEncoding_iff_exists_append {k r : ℕ} {F : Type*}
    (enc : (Fin k → F) → (Fin (k + r) → F)) :
    IsSystematicEncoding enc ↔
      ∃ p : (Fin k → F) → (Fin r → F), ∀ x, enc x = Fin.append x (p x) := by
  refine ⟨fun henc ↦ ⟨fun x j ↦ enc x (Fin.natAdd k j), fun x ↦ ?_⟩, ?_⟩
  · ext idx
    by_cases h : idx.1 < k
    · have hidx : idx = Fin.castAdd r ⟨idx.1, h⟩ := Fin.ext rfl
      rw [hidx, Fin.append_left, henc]
    · have hr : idx.1 - k < r := by have := idx.2; omega
      have hidx : idx = Fin.natAdd k ⟨idx.1 - k, hr⟩ := Fin.ext (by simp; omega)
      rw [hidx, Fin.append_right]
  · rintro ⟨p, hp⟩ x i
    rw [hp x, Fin.append_left]

/-- Predicate that `enc` defines an `(f : d_f)_p`-function-correcting symbol-pair code
(plain FCSPC without additional data-protection constraint). -/
def IsFCSPC {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d_f : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  IsSystematicEncoding enc ∧
    ∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (enc x₁) (enc x₂)

/-- Definitional expansion of `IsFCSPC`. -/
theorem isFCSPC_def {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d_f : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)) :
    IsFCSPC f d_f enc = (IsSystematicEncoding enc ∧
      ∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (enc x₁) (enc x₂)) := rfl

/-- Equivalence characterization of `IsFCSPC`. -/
@[simp, grind =]
theorem isFCSPC_iff {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {d_f : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)} :
    IsFCSPC f d_f enc ↔ IsSystematicEncoding enc ∧
      ∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (enc x₁) (enc x₂) := Iff.rfl

/-- Predicate that `enc` defines a Hamming `(f : d_f)_H`-function-correcting code. -/
def IsFCC {k r : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (d_f : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  IsSystematicEncoding enc ∧
    ∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ hammingDist (enc x₁) (enc x₂)

/-- Equivalence characterization of `IsFCC`. -/
@[simp, grind =]
theorem isFCC_iff {k r : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {d_f : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)} :
    IsFCC f d_f enc ↔ IsSystematicEncoding enc ∧
      ∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ hammingDist (enc x₁) (enc x₂) := Iff.rfl

/-- The first pair-distance requirement matrix `D_f^{(1)}(t, u_0, ..., u_{M-1})` (`def:PDRM`). -/
def pdrm1 {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (t : ℕ) (u : Fin M → (Fin k → F)) : Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦ if f (u i) ≠ f (u j) then 2 * t - bSymbolDist 2 (u i) (u j) else 0

/-- The second pair-distance requirement matrix `D_f^{(2)}(t, u_0, ..., u_{M-1})` (`def:PDRM`). -/
def pdrm2 {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (t : ℕ) (u : Fin M → (Fin k → F)) : Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦ if f (u i) ≠ f (u j) then 2 * t + 2 - bSymbolDist 2 (u i) (u j) else 0

/-- Entry evaluation of `pdrm1`. -/
@[simp, grind =]
theorem pdrm1_apply {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (t : ℕ) (u : Fin M → (Fin k → F)) (i j : Fin M) :
    pdrm1 f t u i j =
      if f (u i) ≠ f (u j) then 2 * t - bSymbolDist 2 (u i) (u j) else 0 := rfl

/-- Entry evaluation of `pdrm2`. -/
@[simp, grind =]
theorem pdrm2_apply {k M : ℕ} {F β : Type*} [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (t : ℕ) (u : Fin M → (Fin k → F)) (i j : Fin M) :
    pdrm2 f t u i j =
      if f (u i) ≠ f (u j) then 2 * t + 2 - bSymbolDist 2 (u i) (u j) else 0 := rfl

/-- Predicate that `p : Fin M → (Fin r → F)` realizes a `D`-irregular-pair-distance code
(`D_p`-code): `D i j ≤ bSymbolDist 2 (p i) (p j)` for all `i, j : Fin M`. -/
def IsPairMatrixCode {M r : ℕ} {F : Type*} [DecidableEq F]
    (D : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → (Fin r → F)) : Prop :=
  ∀ i j : Fin M, D i j ≤ bSymbolDist 2 (p i) (p j)

/-- Equivalence characterization of `IsPairMatrixCode`. -/
@[simp, grind =]
theorem isPairMatrixCode_iff {M r : ℕ} {F : Type*} [DecidableEq F]
    {D : Matrix (Fin M) (Fin M) ℕ} {p : Fin M → (Fin r → F)} :
    IsPairMatrixCode D p ↔ ∀ i j : Fin M, D i j ≤ bSymbolDist 2 (p i) (p j) := Iff.rfl

/-- Predicate that `p : Fin M → (Fin r → F)` is a code of cardinality `M` with pairwise
symbol-pair distance at least `D` between distinct codewords. -/
def IsPairDistCode {M r : ℕ} {F : Type*} [DecidableEq F]
    (D : ℕ) (p : Fin M → (Fin r → F)) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin M, i ≠ j → D ≤ bSymbolDist 2 (p i) (p j)

/-- Equivalence characterization of `IsPairDistCode`. -/
@[simp, grind =]
theorem isPairDistCode_iff {M r : ℕ} {F : Type*} [DecidableEq F]
    {D : ℕ} {p : Fin M → (Fin r → F)} :
    IsPairDistCode D p ↔
      Function.Injective p ∧ ∀ i j : Fin M, i ≠ j → D ≤ bSymbolDist 2 (p i) (p j) := Iff.rfl

/-- Predicate that `p : Fin M → (Fin r → F)` is a code of cardinality `M` with pairwise
Hamming distance at least `D` between distinct codewords. -/
def IsHammingDistCode {M r : ℕ} {F : Type*} [DecidableEq F]
    (D : ℕ) (p : Fin M → (Fin r → F)) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin M, i ≠ j → D ≤ hammingDist (p i) (p j)

/-- Equivalence characterization of `IsHammingDistCode`. -/
@[simp, grind =]
theorem isHammingDistCode_iff {M r : ℕ} {F : Type*} [DecidableEq F]
    {D : ℕ} {p : Fin M → (Fin r → F)} :
    IsHammingDistCode D p ↔
      Function.Injective p ∧ ∀ i j : Fin M, i ≠ j → D ≤ hammingDist (p i) (p j) := Iff.rfl

/-- Minimum length `N_p(D)` of a `D_p`-code over alphabet `F` (when `D` has vanishing diagonal).
-/
noncomputable def minLengthPairMatrix (F : Type*) [DecidableEq F] {M : ℕ}
    (D : Matrix (Fin M) (Fin M) ℕ) : ℕ :=
  sInf {r : ℕ | ∃ p : Fin M → (Fin r → F), IsPairMatrixCode D p}

/-- Minimum length `N_p(M, D)` of a code of cardinality `M` over `F` with minimum symbol-pair
distance at least `D`. -/
noncomputable def minLengthPairConst (F : Type*) [DecidableEq F] (M D : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ p : Fin M → (Fin r → F), IsPairDistCode D p}

/-- Minimum length `N_H(M, D)` of a code of cardinality `M` over `F` with minimum Hamming
distance at least `D`. -/
noncomputable def minLengthHammingConst (F : Type*) [DecidableEq F] (M D : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ p : Fin M → (Fin r → F), IsHammingDistCode D p}

/-- Every `IsHammingDistCode D` with `1 ≤ D` induces an `IsPairDistCode D`. -/
theorem IsHammingDistCode.toIsPairDistCode {M r D : ℕ} {F : Type*} [DecidableEq F]
    {p : Fin M → (Fin r → F)} (hp : IsHammingDistCode D p) :
    IsPairDistCode D p := by
  refine ⟨hp.1, fun i j hij ↦ ?_⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact Nat.zero_le _
  · have hd := hp.2 i j hij
    have hr : 0 < r := by
      have := hammingDist_le_card_fintype (x := p i) (y := p j)
      simp only [Fintype.card_fin] at this
      omega
    rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := p i) (y := p j)) with heq | hlt
    · simp only [Fintype.card_fin] at heq
      have hne : ∀ t : Fin r, p i t ≠ p j t := by
        by_contra hcon
        push Not at hcon
        obtain ⟨t₀, ht₀⟩ := hcon
        have hlt_card : (Finset.univ.filter fun t : Fin r ↦ p i t ≠ p j t).card <
            (Finset.univ : Finset (Fin r)).card :=
          Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
            (Finset.mem_filter.mp (hsub (Finset.mem_univ t₀))).2 ht₀⟩
        simp only [Finset.card_univ, Fintype.card_fin] at hlt_card
        rw [← hammingDist] at hlt_card
        omega
      have hall : ∀ t : Fin r, bSymbolRead 2 r (p i) t ≠ bSymbolRead 2 r (p j) t := fun t heq' ↦
        hne t (by simpa using congrFun heq' 0)
      have hcard : bSymbolDist 2 (p i) (p j) = r := by
        rw [bSymbolDist_def, hammingDist, Finset.card_filter_eq_iff.mpr (fun t _ ↦ hall t),
          Finset.card_univ, Fintype.card_fin]
      omega
    · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
      have heq_sub : bSymbolDist 2 (p i) (p j) =
          bSymbolWeight 2 (fun t ↦ if p i t = p j t then (0 : ZMod 2) else 1) := by
        rw [bSymbolDist_def, bSymbolWeight_def, hammingDist, hammingNorm]
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        refine not_congr ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ funext fun s ↦ ?_⟩
        · have hs := congrFun h s
          rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at hs
          rw [bSymbolRead_apply_val]
          simp [hs]
        · have hs := congrFun h s
          rw [bSymbolRead_apply_val] at hs
          have hs' : p i ⟨(t.1 + s.1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ =
              p j ⟨(t.1 + s.1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
            by_contra hne
            simp [hne] at hs
          rw [bSymbolRead_apply_val, bSymbolRead_apply_val, hs']
      have hnorm : hammingNorm (fun t : Fin r ↦ if p i t = p j t then (0 : ZMod 2) else 1) =
          hammingDist (p i) (p j) := by
        rw [hammingNorm, hammingDist]; congr 1; ext t; simp
      have hpos_norm :
          0 < hammingNorm (fun t : Fin r ↦ if p i t = p j t then (0 : ZMod 2) else 1) := by
        rw [hnorm]; omega
      have hle_norm :
          hammingNorm (fun t : Fin r ↦ if p i t = p j t then (0 : ZMod 2) else 1) ≤
            r - (2 - 1) := by
        rw [hnorm]; simp only [Fintype.card_fin] at hlt; omega
      have hcb := hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := r)
        (by omega) (by omega)
        (y := fun t ↦ if p i t = p j t then (0 : ZMod 2) else 1) hpos_norm hle_norm
      rw [hnorm, ← heq_sub] at hcb
      omega

/-- Existence of a Hamming code of size `M` and distance `D` over a field `F`:
`minLengthHammingConst F M D` is always attained. -/
theorem exists_isHammingDistCode {F : Type*} [Field F] [DecidableEq F]
    (M D : ℕ) :
    ∃ r : ℕ, ∃ p : Fin M → (Fin r → F), IsHammingDistCode D p := by
  let L := max D 1
  refine ⟨M * L, fun i t ↦ if t.1 / L = i.1 then 1 else 0, ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · by_contra hne
    have hlt : i.1 * L < M * L := Nat.mul_lt_mul_of_pos_right i.2 (by omega)
    have hval := congrFun hij ⟨i.1 * L, hlt⟩
    have h1 : (i.1 * L) / L = i.1 := Nat.mul_div_cancel i.1 (by omega)
    have hij_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    simp only [h1, ↓reduceIte, hij_val] at hval
    exact one_ne_zero hval
  · let idx : Fin L → Fin (M * L) := fun t ↦
      ⟨i.1 * L + t.1, by have hi := i.2; have ht := t.2; nlinarith⟩
    have hsub : Finset.univ.image idx ⊆
        Finset.univ.filter fun u : Fin (M * L) ↦
          (if u.1 / L = i.1 then (1 : F) else 0) ≠ (if u.1 / L = j.1 then 1 else 0) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨t, -, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hdiv : (idx t).1 / L = i.1 := by
        dsimp [idx]
        rw [Nat.add_comm, Nat.add_mul_div_right t.1 i.1 (by omega),
          Nat.div_eq_of_lt t.2, zero_add]
      have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hdiv, hij_val]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [idx] at this; omega))] at hcard
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    dsimp only
    rw [← hammingDist] at hcard
    have hDL : D ≤ L := le_max_left D 1
    omega

/-- Existence of a symbol-pair code of size `M` and distance `D` over a field `F`:
`minLengthPairConst F M D` is always attained. -/
theorem exists_isPairDistCode {F : Type*} [Field F] [DecidableEq F]
    (M D : ℕ) :
    ∃ r : ℕ, ∃ p : Fin M → (Fin r → F), IsPairDistCode D p := by
  obtain ⟨r, p, hp⟩ := exists_isHammingDistCode (F := F) M D
  exact ⟨r, p, hp.toIsPairDistCode⟩

/-- Existence of a `D_p`-code whenever `D` has zero diagonal over a field `F`. -/
theorem exists_isPairMatrixCode {F : Type*} [Field F] [DecidableEq F]
    {M : ℕ} (D : Matrix (Fin M) (Fin M) ℕ) (hdiag : ∀ i, D i i = 0) :
    ∃ r : ℕ, ∃ p : Fin M → (Fin r → F), IsPairMatrixCode D p := by
  let Dmax := (Finset.univ ×ˢ Finset.univ).sup fun ij : Fin M × Fin M ↦ D ij.1 ij.2
  obtain ⟨r, p, hp⟩ := exists_isPairDistCode (F := F) M Dmax
  refine ⟨r, p, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · let ij : Fin M × Fin M := (i, j)
    exact (Finset.le_sup (f := fun p : Fin M × Fin M ↦ D p.1 p.2)
      (Finset.mem_product.mpr ⟨Finset.mem_univ ij.1, Finset.mem_univ ij.2⟩)).trans (hp.2 i j hij)

/-- Attainment of `minLengthHammingConst F M D`. -/
theorem exists_isHammingDistCode_eq {F : Type*} [Field F] [DecidableEq F]
    (M D : ℕ) :
    ∃ p : Fin M → (Fin (minLengthHammingConst F M D) → F), IsHammingDistCode D p :=
  Nat.sInf_mem (s := {r : ℕ | ∃ p : Fin M → (Fin r → F), IsHammingDistCode D p})
    (exists_isHammingDistCode (F := F) M D)

/-- Attainment of `minLengthPairConst F M D`. -/
theorem exists_isPairDistCode_eq {F : Type*} [Field F] [DecidableEq F]
    (M D : ℕ) :
    ∃ p : Fin M → (Fin (minLengthPairConst F M D) → F), IsPairDistCode D p :=
  Nat.sInf_mem (s := {r : ℕ | ∃ p : Fin M → (Fin r → F), IsPairDistCode D p})
    (exists_isPairDistCode (F := F) M D)

/-- Attainment of `minLengthPairMatrix F D` when `D` has zero diagonal. -/
theorem exists_isPairMatrixCode_eq {F : Type*} [Field F] [DecidableEq F]
    {M : ℕ} (D : Matrix (Fin M) (Fin M) ℕ) (hdiag : ∀ i, D i i = 0) :
    ∃ p : Fin M → (Fin (minLengthPairMatrix F D) → F), IsPairMatrixCode D p :=
  Nat.sInf_mem (s := {r : ℕ | ∃ p : Fin M → (Fin r → F), IsPairMatrixCode D p})
    (exists_isPairMatrixCode (F := F) D hdiag)

/-- Lower bound on `minLengthPairMatrix` from any `D_p`-code. -/
theorem minLengthPairMatrix_le {F : Type*} [DecidableEq F] {M r : ℕ}
    {D : Matrix (Fin M) (Fin M) ℕ} {p : Fin M → (Fin r → F)} (hp : IsPairMatrixCode D p) :
    minLengthPairMatrix F D ≤ r :=
  Nat.sInf_le ⟨p, hp⟩

/-- Lower bound on `minLengthPairConst` from any `IsPairDistCode`. -/
theorem minLengthPairConst_le {F : Type*} [DecidableEq F] {M r D : ℕ}
    {p : Fin M → (Fin r → F)} (hp : IsPairDistCode D p) :
    minLengthPairConst F M D ≤ r :=
  Nat.sInf_le ⟨p, hp⟩

/-- Lower bound on `minLengthHammingConst` from any `IsHammingDistCode`. -/
theorem minLengthHammingConst_le {F : Type*} [DecidableEq F] {M r D : ℕ}
    {p : Fin M → (Fin r → F)} (hp : IsHammingDistCode D p) :
    minLengthHammingConst F M D ≤ r :=
  Nat.sInf_le ⟨p, hp⟩

/-- Exact evaluation `minLengthPairConst F 2 D = D` for `1 ≤ D` over a field `F`. -/
theorem minLengthPairConst_two {F : Type*} [Field F] [DecidableEq F] {D : ℕ} (hD : 1 ≤ D) :
    minLengthPairConst F 2 D = D := by
  refine le_antisymm ?_ ?_
  · refine minLengthPairConst_le (p := fun i : Fin 2 ↦ fun _ : Fin D ↦ if i = 0 then (0 : F) else 1)
      ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have h01 := congrFun hij ⟨0, hD⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · have : NeZero D := ⟨Nat.ne_of_gt hD⟩
      have h10 : (1 : F) ≠ 0 := one_ne_zero
      have hwt : bSymbolWeight 2 (fun _ : Fin D ↦ (1 : F)) = D := by
        rw [bSymbolWeight_def, hammingNorm]
        have hfilt : (Finset.univ.filter fun t : Fin D ↦
            bSymbolRead 2 D (fun _ ↦ (1 : F)) t ≠ 0) = Finset.univ :=
          Finset.filter_eq_self.mpr fun t _ h0 ↦ h10 (by simpa using congrFun h0 0)
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
      have h0 : (fun _ : Fin D ↦ (0 : F)) = 0 := rfl
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change D ≤ bSymbolDist 2 (fun _ : Fin D ↦ (0 : F)) (fun _ : Fin D ↦ (1 : F))
        rw [h0, bSymbolDist_zero_left]
        exact hwt.symm.le
      · change D ≤ bSymbolDist 2 (fun _ : Fin D ↦ (1 : F)) (fun _ : Fin D ↦ (0 : F))
        rw [h0, bSymbolDist_zero_right]
        exact hwt.symm.le
      · exact absurd rfl hij
  · obtain ⟨p, _, hp⟩ := exists_isPairDistCode_eq (F := F) 2 D
    exact (hp 0 1 (by decide)).trans (bSymbolDist_le 2 (p 0) (p 1))

end EncodingsAndMatrices

/-! ### 4. Cayley Graph Components and Hamming $\alpha$-Distance Graph -/

section CayleyAndAlphaGraph

/-- Canonical equivalence between the connected components of `SimpleGraph.addCayley s` on an
additive group `G` and the left cosets `G ⧸ AddSubgroup.closure s`. -/
def addCayleyComponentEquiv {G : Type*} [AddGroup G] (s : Set G) :
    (SimpleGraph.addCayley s).ConnectedComponent ≃ G ⧸ AddSubgroup.closure s where
  toFun c := Quot.liftOn c (fun g : G ↦ (g : G ⧸ AddSubgroup.closure s)) fun _ _ huv ↦
    Quotient.sound ((QuotientAddGroup.leftRel_apply).mpr
      (SimpleGraph.reachable_addCayley_iff.mp huv))
  invFun q := Quotient.liftOn q (fun g : G ↦ (SimpleGraph.addCayley s).connectedComponentMk g)
    fun _ _ huv ↦ SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.reachable_addCayley_iff.mpr ((QuotientAddGroup.leftRel_apply).mp huv))
  left_inv c := SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) c
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

/-- Evaluation of `addCayleyComponentEquiv` on a connected component representative. -/
@[simp]
theorem addCayleyComponentEquiv_mk {G : Type*} [AddGroup G] (s : Set G) (g : G) :
    addCayleyComponentEquiv s ((SimpleGraph.addCayley s).connectedComponentMk g) =
      (g : G ⧸ AddSubgroup.closure s) := rfl

/-- If `AddSubgroup.closure s ≠ ⊤` in an additive group `G`, then `SimpleGraph.addCayley s` is
disconnected and its connected components correspond bijectively to the cosets of
`AddSubgroup.closure s` (via `(addCayley s).Reachable u v ↔ -u + v ∈ AddSubgroup.closure s`). -/
theorem addCayley_not_connected_and_components_eq_cosets {G : Type*} [AddGroup G] {s : Set G}
    (hgen : AddSubgroup.closure s ≠ ⊤) :
    ¬ (SimpleGraph.addCayley s).Connected ∧
      (∀ u v : G, (SimpleGraph.addCayley s).Reachable u v ↔ -u + v ∈ AddSubgroup.closure s) :=
  ⟨fun hconn ↦ hgen ((SimpleGraph.connected_addCayley_iff_closure_eq_top s).mp hconn),
    fun _ _ ↦ SimpleGraph.reachable_addCayley_iff⟩

/-- In an additive group `G`, every connected component of `SimpleGraph.addCayley s` has
cardinality `Nat.card (AddSubgroup.closure s)`. -/
theorem natCard_connectedComponent_addCayley {G : Type*} [AddGroup G]
    (s : Set G) (c : (SimpleGraph.addCayley s).ConnectedComponent) :
    Nat.card c.supp = Nat.card (AddSubgroup.closure s) := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h g =>
    refine Nat.card_congr
      ⟨fun ⟨x, hx⟩ ↦ ⟨-g + x,
          SimpleGraph.reachable_addCayley_iff.mp (SimpleGraph.ConnectedComponent.eq.mp hx.symm)⟩,
       fun ⟨y, hy⟩ ↦ ⟨g + y,
          (SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.reachable_addCayley_iff.mpr (by simpa using hy))).symm⟩,
       fun ⟨x, hx⟩ ↦ Subtype.ext (by simp), fun ⟨y, hy⟩ ↦ Subtype.ext (by simp)⟩

/-- In an additive group `G`, whenever a connected component `c` of `SimpleGraph.addCayley s` and
`AddSubgroup.closure s` are finite, `Fintype.card c.supp = Fintype.card (AddSubgroup.closure s)`. -/
theorem card_connectedComponent_addCayley {G : Type*} [AddGroup G]
    (s : Set G) (c : (SimpleGraph.addCayley s).ConnectedComponent)
    [Fintype c.supp] [Fintype (AddSubgroup.closure s)] :
    Fintype.card c.supp = Fintype.card (AddSubgroup.closure s) := by
  rw [← Nat.card_eq_fintype_card (α := c.supp),
    ← Nat.card_eq_fintype_card (α := AddSubgroup.closure s)]
  exact natCard_connectedComponent_addCayley s c

/-- The total number of connected components of `SimpleGraph.addCayley s` on an additive
group `G` satisfies `Nat.card (addCayley s).ConnectedComponent * Nat.card (closure s) = Nat.card G`.
-/
theorem card_components_mul_closure_addCayley {G : Type*} [AddGroup G]
    (s : Set G) :
    Nat.card (SimpleGraph.addCayley s).ConnectedComponent * Nat.card (AddSubgroup.closure s) =
      Nat.card G := by
  rw [Nat.card_congr (addCayleyComponentEquiv s)]
  change (AddSubgroup.closure s).index * Nat.card (AddSubgroup.closure s) = Nat.card G
  exact AddSubgroup.index_mul_card (AddSubgroup.closure s)

/-- The Hamming `α`-distance graph `G_H^α(C)` on a code `C : Set (Fin n → F)`: distinct
codewords `c₁, c₂ ∈ C` are adjacent iff `hammingDist c₁ c₂ ≤ α`. -/
def hammingAlphaGraph {n : ℕ} {F : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (α : ℕ) : SimpleGraph C where
  Adj u v := u ≠ v ∧ hammingDist u.1 v.1 ≤ α
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `hammingAlphaGraph`. -/
@[simp, grind =]
theorem hammingAlphaGraph_adj {n : ℕ} {F : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (α : ℕ) (u v : C) :
    (hammingAlphaGraph C α).Adj u v ↔ u ≠ v ∧ hammingDist u.1 v.1 ≤ α := Iff.rfl

/-- The Hamming generating set `S_α^H = {c ∈ C : 0 < w_H(c) ≤ α}` inside the additive group `C`. -/
def hammingGenSet {n : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) : Set C :=
  {c : C | 0 < hammingNorm c.1 ∧ hammingNorm c.1 ≤ α}

/-- Membership characterization for `hammingGenSet`. -/
@[simp, grind =]
theorem mem_hammingGenSet {n : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) (c : C) :
    c ∈ hammingGenSet C α ↔ 0 < hammingNorm c.1 ∧ hammingNorm c.1 ≤ α := Iff.rfl

/-- **Cayley graph isomorphism for Hamming `α`-distance graphs**: for any linear code `C` and
integer `α`, `G_H^α(C) ≅ Cay(C, S_α^H)`. -/
def hammingAlphaGraph_iso_addCayley {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) :
    hammingAlphaGraph (C : Set (Fin n → F)) α ≃g
      SimpleGraph.addCayley (hammingGenSet C α) where
  toEquiv := Equiv.refl C
  map_rel_iff' {u v} := by
    simp only [hammingAlphaGraph_adj, SimpleGraph.addCayley_adj, mem_hammingGenSet]
    have hdist : hammingDist u.1 v.1 = hammingNorm (u.1 - v.1) :=
      TauCeti.hammingDist_eq_hammingNorm_sub u.1 v.1
    have hneg : hammingNorm (-u.1 + v.1) = hammingNorm (u.1 - v.1) := by
      rw [show -u.1 + v.1 = -(u.1 - v.1) by abel, TauCeti.hammingNorm_neg]
    have hne : u ≠ v → -u + v ≠ 0 := fun huv h ↦
      huv (by simpa using (congrArg (u + ·) h).symm)
    have hpos : -u + v ≠ 0 → 0 < hammingNorm (-u.1 + v.1) := by
      intro h
      rw [← hammingDist_zero_right (-u.1 + v.1), Nat.pos_iff_ne_zero]
      change ¬(hammingDist (-u.1 + v.1) 0 = 0)
      rw [hammingDist_eq_zero]
      exact fun heq ↦ h (Subtype.ext (by simpa using heq))
    refine ⟨fun ⟨huv, hmem⟩ ↦ ⟨huv, ?_⟩,
      fun ⟨huv, hle⟩ ↦ ⟨huv, Or.inl ⟨hpos (hne huv), ?_⟩⟩⟩
    · rcases hmem with hmem | hmem
      · have h' : hammingNorm (-u.1 + v.1) ≤ α := hmem.2
        rwa [hneg, ← hdist] at h'
      · have h' : hammingNorm (-v.1 + u.1) ≤ α := hmem.2
        have hneg2 : hammingNorm (-v.1 + u.1) = hammingNorm (u.1 - v.1) := by
          rw [show -v.1 + u.1 = u.1 - v.1 by abel]
        rwa [hneg2, ← hdist] at h'
    · change hammingNorm (-u.1 + v.1) ≤ α
      rwa [hneg, ← hdist]

end CayleyAndAlphaGraph

end Papers.arxiv_2609_10989
