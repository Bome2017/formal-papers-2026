module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.ClusteringSelection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Block Truncated Wavefunctions and Interlacing Contraction

Infrastructure for Lemma 4.5 (`difference of products norms`, `FQHS_as_MPS_CMP.tex`,
lines 1896--1978) and Proposition 4.6:
- `voidSegment_voidSegment`, `bConcat_voidSegment_mid`, `subMonomerSet_subMonomerSet`,
  `isTruncSeg_voidSegment_append_iff`, `norm_sq_cylSegWavefn_voidSegment_append`: iterated
  sub-block restriction and exact factorization of truncated wavefunctions `cylBlockWavefnAB`.
- `boundaryFinset_injective`, `norm_sq_cylSegWavefn_le_exp_nonBoundary`,
  `sum_disjoint_boundary_pairs_le`: universal `-(6/5)` slack contraction across interlacing
  segmentations with disjoint interior boundaries (eliminating the composition-vs-partition
  counting slip on `L1974`--`L1976`).
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

/-! ### 1. Sub-Block Truncated Wavefunctions and Splitting Identities -/

section SubBlockWavefunctions

private lemma voidSegment_congr {N u₁ v₁ u₂ v₂ : ℕ} (b : OrdPartition N)
    (h₁ : v₁ ≤ N) (h₂ : v₂ ≤ N) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    voidSegment b u₁ v₁ h₁ = (voidSegment b u₂ v₂ h₂).cast (by omega) := by
  subst hu; subst hv; ext; rfl

/-- Iterated `voidSegment` composition: restricting `voidSegment b u v` (`u ≤ v ≤ N`) to `[i, j)`
(`i ≤ j ≤ v - u`) agrees with `voidSegment b (u + i) (u + j)`. -/
theorem voidSegment_voidSegment {N u v : ℕ} (b : OrdPartition N) (huv : u ≤ v) (hv : v ≤ N)
    {i j : ℕ} (_hij : i ≤ j) (hj : j ≤ v - u) :
    voidSegment (voidSegment b u v hv) i j hj =
      (voidSegment b (u + i) (u + j) (by omega)).cast (by omega) := by
  ext k
  let k' : Fin (u + j - (u + i)) := Fin.cast (by omega) k
  have hk' : k'.1 = k.1 := rfl
  change voidSegment (voidSegment b u v hv) i j hj k =
    voidSegment b (u + i) (u + j) (by omega) k'
  simp only [voidSegment_apply]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rcases Nat.eq_zero_or_pos u with rfl | hu0
    · simp only [lt_irrefl, false_and, ↓reduceDIte, zero_add, add_zero, tsub_zero]
      exact congrArg b (Fin.ext rfl)
    · have h1 : 0 < u ∧ u ≤ N := ⟨hu0, by omega⟩
      simp only [lt_irrefl, false_and, ↓reduceDIte, zero_add, add_zero, tsub_zero, h1, and_self]
      exact congrArg (· - b ⟨u - 1, by omega⟩) (congrArg b (Fin.ext rfl))
  · rcases Nat.eq_zero_or_pos u with rfl | hu0
    · have h1 : 0 < i ∧ i ≤ v - 0 := ⟨hi0, by omega⟩
      have h2 : 0 < i ∧ i ≤ N := ⟨hi0, by omega⟩
      simp only [h1, h2, and_self, ↓reduceDIte, lt_irrefl, false_and, zero_add]
      have eqk : b ⟨i + k'.1, by omega⟩ = b ⟨i + k.1, by omega⟩ :=
        congrArg b (Fin.ext rfl)
      rw [eqk]; omega
    · have h1 : 0 < i ∧ i ≤ v - u := ⟨hi0, by omega⟩
      have h2 : 0 < u ∧ u ≤ N := ⟨hu0, by omega⟩
      have h3 : 0 < u + i ∧ u + i ≤ N := ⟨by omega, by omega⟩
      simp only [h1, h2, h3, and_self, ↓reduceDIte]
      have hle1 : b ⟨u - 1, by omega⟩ ≤ b ⟨u + (i - 1), by omega⟩ :=
        b.monotone (Fin.mk_le_mk.mpr (by omega))
      have hle2 : b ⟨u + (i - 1), by omega⟩ ≤ b ⟨u + (i + k.1), by omega⟩ :=
        b.monotone (Fin.mk_le_mk.mpr (by omega))
      have eq1 : b ⟨u + i + k'.1, by omega⟩ = b ⟨u + (i + k.1), by omega⟩ :=
        congrArg b (Fin.ext (by dsimp only; rw [hk']; omega))
      have eq2 : b ⟨u + i - 1, by omega⟩ = b ⟨u + (i - 1), by omega⟩ :=
        congrArg b (Fin.ext (by dsimp only; omega))
      rw [eq1, eq2]; omega

/-- Concatenating adjacent void segments `voidSegment b u a` and `voidSegment b a v` (`u ≤ a ≤ v`)
recovers `voidSegment b u v`. -/
theorem bConcat_voidSegment_mid {N u a v : ℕ} (b : OrdPartition N) (hua : u ≤ a) (hav : a ≤ v)
    (hv : v ≤ N) :
    (bConcat (voidSegment b u a (hav.trans hv)) (voidSegment b a v hv)).cast (by omega) =
      voidSegment b u v hv := by
  have hv_sub := bConcat_voidSegment (voidSegment b u v hv) (show a - u ≤ v - u by omega)
  have h1 : voidSegment (voidSegment b u v hv) 0 (a - u) (by omega) =
      (voidSegment b u a (hav.trans hv)).cast (Nat.sub_zero (a - u)).symm := by
    rw [voidSegment_voidSegment b (hua.trans hav) hv (Nat.zero_le (a - u))
      (show a - u ≤ v - u by omega),
      voidSegment_congr b _ (hav.trans hv) (Nat.add_zero u) (Nat.add_sub_of_le hua)]
    ext; rfl
  have h2 : voidSegment (voidSegment b u v hv) (a - u) (v - u) le_rfl =
      (voidSegment b a v hv).cast (by omega) := by
    rw [voidSegment_voidSegment b (hua.trans hav) hv (show a - u ≤ v - u by omega) le_rfl,
      voidSegment_congr b _ hv (Nat.add_sub_of_le hua) (Nat.add_sub_of_le (hua.trans hav))]
    ext; rfl
  ext k
  have hk := congrArg (fun p : OrdPartition (v - u) ↦ p k) hv_sub
  simp only [OrdPartition.cast_apply] at hk ⊢
  rw [← hk]
  by_cases hlt : k.1 < a - u
  · rw [bConcat_apply_lt _ _ (by simpa using hlt), bConcat_apply_lt _ _ (by simpa using hlt), h1]
    simp only [OrdPartition.cast_apply]
    exact congrArg (voidSegment b u a (hav.trans hv)) (Fin.ext rfl)
  · have hge := not_lt.mp hlt
    rw [bConcat_apply_ge _ _ (by simpa using hge), bConcat_apply_ge _ _ (by simpa using hge), h2]
    have hl : (voidSegment b u a (hav.trans hv)).lastVal =
        (voidSegment (voidSegment b u v hv) 0 (a - u) (by omega)).lastVal := by
      rw [h1]
      rcases eq_or_lt_of_le hua with rfl | hpos
      · have h0 : ∀ {M : ℕ} (hM : M = 0) (p : OrdPartition M), p.lastVal = 0 := by
          rintro M rfl p; exact p.lastVal_zero
        rw [h0 (Nat.sub_self u), h0 (by omega)]
      · rw [OrdPartition.lastVal_of_pos _ (by omega), OrdPartition.lastVal_of_pos _ (by omega)]
        exact (congrArg (voidSegment b u a (hav.trans hv)) (Fin.ext (by dsimp))).symm
    rw [hl]; simp only [OrdPartition.cast_apply]
    exact congrArg ((voidSegment (voidSegment b u v hv) 0 (a - u) (by omega)).lastVal + ·)
      (congrArg (voidSegment b a v hv) (Fin.ext (by dsimp)))

/-- Iterated `subMonomerSet` restriction: restricting `subMonomerSet I u v` to `[i, j)` (`j ≤ v-u`)
equals `subMonomerSet I (u + i) (u + j)`. -/
theorem subMonomerSet_subMonomerSet (I : Finset ℕ) {u v i j : ℕ} (_hij : i ≤ j)
    (hj : j ≤ v - u) :
    subMonomerSet (subMonomerSet I u v) i j = subMonomerSet I (u + i) (u + j) := by
  ext y
  simp only [mem_subMonomerSet_iff]
  exact ⟨fun ⟨hy, hiy, huiy⟩ ↦ ⟨by omega, by rwa [← add_assoc] at huiy⟩,
    fun ⟨hy, huiy⟩ ↦ ⟨by omega, by omega, by rwa [add_assoc] at huiy⟩⟩

private lemma monomerActiveLen_cast_eq (q : ℕ) {A B : ℕ} (h : A = B) (p : OrdPartition A)
    (s : Segmentation A) (x : ℕ) :
    monomerActiveLen q (p.cast h) (s.cast h) x = monomerActiveLen q p s x := by
  subst h
  have hp : p.cast rfl = p := by ext; rfl
  have hs : s.cast rfl = s := by ext; rfl
  rw [hp, hs]

private lemma isTruncSeg_cast_ord {q A B l : ℕ} (h : A = B) (p : OrdPartition A) (I : Finset ℕ)
    (s : Segmentation B) :
    isTruncSeg q (p.cast h) I l s ↔ isTruncSeg q p I l (s.cast h.symm) := by
  subst h
  have hp : p.cast rfl = p := by ext; rfl
  have hs : s.cast rfl = s := by ext; rfl
  rw [hp, hs]

private lemma isTruncSeg_voidSegment_congr {q N u₁ v₁ u₂ v₂ l : ℕ} (b : OrdPartition N)
    (I : Finset ℕ) (h₁ : v₁ ≤ N) (h₂ : v₂ ≤ N) (hu : u₁ = u₂) (hv : v₁ = v₂)
    {M : ℕ} (hM₁ : v₁ - u₁ = M) (hM₂ : v₂ - u₂ = M) (s : Segmentation M) :
    isTruncSeg q ((voidSegment b u₁ v₁ h₁).cast hM₁) (subMonomerSet I u₁ v₁) l s ↔
      isTruncSeg q ((voidSegment b u₂ v₂ h₂).cast hM₂) (subMonomerSet I u₂ v₂) l s := by
  subst hu; subst hv; rfl

/-- Splitting `isTruncSeg` across an arbitrary sub-block cut `u ≤ a ≤ v ≤ N` (`0 < l`). -/
theorem isTruncSeg_voidSegment_append_iff {q N u a v l : ℕ} (hl : 0 < l) (hua : u ≤ a)
    (hav : a ≤ v) (hv : v ≤ N) (b : OrdPartition N) (I : Finset ℕ)
    (s₁ : Segmentation (a - u)) (s₂ : Segmentation (v - a)) :
    isTruncSeg q (voidSegment b u v hv) (subMonomerSet I u v) l
        ((s₁.append s₂).cast (by omega)) ↔
      isTruncSeg q (voidSegment b u a (hav.trans hv)) (subMonomerSet I u a) l s₁ ∧
        isTruncSeg q (voidSegment b a v hv) (subMonomerSet I a v) l s₂ := by
  let s₂' : Segmentation (v - u - (a - u)) := s₂.cast (by omega)
  have happ : ((s₁.append s₂).cast (by omega) : Segmentation (v - u)) =
      (s₁.append s₂').cast (Nat.add_sub_of_le (show a - u ≤ v - u by omega)) :=
    Segmentation.ext (by simp [s₂'])
  rw [happ, isTruncSeg_append_iff q hl (show a - u ≤ v - u by omega)
    (voidSegment b u v hv) (subMonomerSet I u v) s₁ s₂',
    voidSegment_voidSegment b (hua.trans hav) hv (Nat.zero_le _) (show a - u ≤ v - u by omega),
    voidSegment_voidSegment b (hua.trans hav) hv (show a - u ≤ v - u by omega) le_rfl,
    subMonomerSet_subMonomerSet I (Nat.zero_le _) (show a - u ≤ v - u by omega),
    subMonomerSet_subMonomerSet I (show a - u ≤ v - u by omega) le_rfl]
  have hs : ∀ {M K : ℕ} (h1 : M = K) (t : Segmentation M), (t.cast h1).cast h1.symm = t := by
    rintro M K rfl t; ext; rfl
  refine and_congr ?_ ?_
  · rw [isTruncSeg_voidSegment_congr b I _ (hav.trans hv) (Nat.add_zero u)
      (Nat.add_sub_of_le hua) _ (Nat.sub_zero (a - u)).symm, isTruncSeg_cast_ord]
    simp
  · dsimp only [s₂']
    rw [isTruncSeg_voidSegment_congr b I _ hv (Nat.add_sub_of_le hua)
      (Nat.add_sub_of_le (hua.trans hav)) _ (by omega), isTruncSeg_cast_ord, hs]

/-- Multiplicativity of `‖cylSegWavefn‖²` across an arbitrary sub-block cut `u ≤ a ≤ v ≤ N`. -/
theorem norm_sq_cylSegWavefn_voidSegment_append {q N u a v : ℕ} (hq : 1 ≤ q) (hua : u ≤ a)
    (hav : a ≤ v) (hv : v ≤ N) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N)
    (s₁ : Segmentation (a - u)) (s₂ : Segmentation (v - a)) :
    ‖cylSegWavefn q γ (voidSegment b u v hv) ((s₁.append s₂).cast (by omega))‖ ^ 2 =
      ‖cylSegWavefn q γ (voidSegment b u a (hav.trans hv)) s₁‖ ^ 2 *
        ‖cylSegWavefn q γ (voidSegment b a v hv) s₂‖ ^ 2 := by
  have hb := bConcat_voidSegment_mid b hua hav hv
  have hcast : ∀ {M K : ℕ} (h : M = K) (p : OrdPartition M) (s : Segmentation M),
      ‖cylSegWavefn q γ (p.cast h) (s.cast h)‖ ^ 2 = ‖cylSegWavefn q γ p s‖ ^ 2 := by
    rintro M K rfl p s
    have hp : p.cast rfl = p := by ext; rfl
    simp [hp]
  rw [← hb, hcast, norm_sq_cylSegWavefn_append hq γ]

/-- Outer void-segment norm product bound `‖Ψ_{b[0,u)}‖² ‖Ψ_{b[v,N)}‖² ≤ ‖Ψ_{b,N}‖²`
for `u ≤ v ≤ N`. -/
theorem norm_sq_cylWavefn_outer_voidSegment_le {q N u v : ℕ} (hq : 1 ≤ q) (huv : u ≤ v)
    (hv : v ≤ N) (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) :
    ‖cylWavefn q γ (voidSegment b 0 u (huv.trans hv))‖ ^ 2 *
        ‖cylWavefn q γ (voidSegment b v N le_rfl)‖ ^ 2 ≤
      ‖cylWavefn q γ b‖ ^ 2 := by
  have hsum : u + (v - u) + (N - v) = N := by omega
  have h3 := norm_sq_cylWavefn_three_voidSegment_le hq hsum γ b
  dsimp only at h3
  have h1 : ‖cylWavefn q γ ((voidSegment b 0 u (huv.trans hv)).cast (Nat.sub_zero u))‖ ^ 2 =
      ‖cylWavefn q γ (voidSegment b 0 u (huv.trans hv))‖ ^ 2 :=
    norm_sq_cylWavefn_cast q γ _ _
  have h2 : ‖cylWavefn q γ
      ((voidSegment b (u + (v - u)) N le_rfl).cast (by omega : N - (u + (v - u)) = N - v))‖ ^ 2 =
      ‖cylWavefn q γ (voidSegment b v N le_rfl)‖ ^ 2 := by
    rw [norm_sq_cylWavefn_cast, voidSegment_congr b le_rfl le_rfl (Nat.add_sub_of_le huv) rfl,
      norm_sq_cylWavefn_cast]
  rw [h1, h2] at h3; exact h3

/-- `(A, B)`-tailored truncated cylinder wavefunction `Ψ_{b[u, v)}^{(AB)}` on a monomer sub-block
`[u, v)` (`v ≤ N`). -/
@[expose] def cylBlockWavefnAB (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (A B : LocalObs) (u v : ℕ) (hv : v ≤ N) : CylSectorSpace q γ (v - u) :=
  cylTruncWavefn q γ (voidSegment b u v hv) (subMonomerSet (truncIntervalAB q b A B) u v)
    (obsDist A B / 3)

/-- Definitional unfolding of `cylBlockWavefnAB`. -/
theorem cylBlockWavefnAB_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (A B : LocalObs) (u v : ℕ) (hv : v ≤ N) :
    cylBlockWavefnAB q γ b A B u v hv =
      cylTruncWavefn q γ (voidSegment b u v hv) (subMonomerSet (truncIntervalAB q b A B) u v)
        (obsDist A B / 3) := rfl

/-- On the full monomer range `[0, N)`, `‖cylBlockWavefnAB q γ b A B 0 N‖² = ‖cylWavefnAB‖²`. -/
theorem norm_sq_cylBlockWavefnAB_zero_self {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (A B : LocalObs) :
    ‖cylBlockWavefnAB q γ b A B 0 N le_rfl‖ ^ 2 = ‖cylWavefnAB q γ b A B‖ ^ 2 := by
  have hsub : subMonomerSet (truncIntervalAB q b A B) 0 N = truncIntervalAB q b A B := by
    ext y
    simp only [mem_subMonomerSet_iff, Nat.sub_zero, zero_add]
    exact ⟨fun h ↦ h.2, fun hy ↦ ⟨(Finset.mem_filter.mp hy).2, hy⟩⟩
  rw [cylBlockWavefnAB, hsub, cylWavefnAB_def, cylWavefnABWith_def,
    norm_sq_cylTruncWavefn hq, norm_sq_cylTruncWavefn hq]
  have hb0 : (voidSegment b 0 N le_rfl).cast (Nat.sub_zero N) = b := by
    ext i; simp [voidSegment_apply]
  refine Finset.sum_bij (fun s _ ↦ s.cast (Nat.sub_zero N))
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
      rw [← hb0, monomerActiveLen_cast_eq]; exact (Finset.mem_filter.mp hs).2 x hx⟩)
    (fun _ _ _ _ h ↦ Segmentation.ext (by simpa using congrArg Segmentation.parts h))
    (fun t ht ↦ ⟨t.cast (Nat.sub_zero N).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun x hx ↦ by
        have ht' := (Finset.mem_filter.mp ht).2 x hx
        rw [← hb0] at ht'
        have ht0 : t = (t.cast (Nat.sub_zero N).symm).cast (Nat.sub_zero N) :=
          Segmentation.ext (by simp)
        rw [ht0, monomerActiveLen_cast_eq] at ht'; exact ht'⟩, Segmentation.ext (by simp)⟩)
    fun s _ ↦ by
      have hseg_eq : cylSegWavefn q γ b (s.cast (Nat.sub_zero N)) =
          cylSectorCast q γ (Nat.sub_zero N) (cylSegWavefn q γ (voidSegment b 0 N le_rfl) s) := by
        rw [cylSegWavefn_cast_eq, hb0]
      rw [hseg_eq, LinearIsometry.norm_map]

end SubBlockWavefunctions

/-! ### 2. Boundary Finset Injectivity and Universal Non-Boundary Slack Bound -/

section BoundarySlack

private lemma list_prefix_of_append_sum_le :
    ∀ {l₁ l₂ r₁ r₂ : List ℕ},
      (∀ m ∈ l₁, 1 ≤ m) → (∀ m ∈ r₁, 1 ≤ m) →
      r₁.sum ≤ l₁.sum → l₁ ++ l₂ = r₁ ++ r₂ →
      ∃ mid : List ℕ, l₁ = r₁ ++ mid ∧ mid ++ l₂ = r₂ ∧
        (∀ m ∈ mid, 1 ≤ m) ∧ mid.sum = l₁.sum - r₁.sum
  | l₁, l₂, [], r₂, hl₁, _, _, happ =>
      ⟨l₁, rfl, happ, hl₁, (Nat.sub_zero _).symm⟩
  | [], _, b :: bs, _, _, hr₁, hle, _ => by
      have hb := hr₁ b List.mem_cons_self
      simp only [List.sum_nil, List.sum_cons] at hle; omega
  | a :: as, l₂, b :: bs, r₂, hl₁, hr₁, hle, happ => by
      simp only [List.cons_append, List.cons.injEq] at happ
      obtain ⟨rfl, hrest⟩ := happ
      simp only [List.sum_cons] at hle
      obtain ⟨mid, hm1, hm2, hm_pos, hm_sum⟩ := list_prefix_of_append_sum_le
        (fun m hm ↦ hl₁ m (List.mem_cons_of_mem a hm))
        (fun m hm ↦ hr₁ m (List.mem_cons_of_mem a hm)) (by omega) hrest
      exact ⟨mid, congrArg (a :: ·) hm1, hm2, hm_pos, by simp [hm_sum]; omega⟩

theorem Segmentation.hasBoundaryAt_zero {M : ℕ} (s : Segmentation M) : s.hasBoundaryAt 0 :=
  ⟨Nat.zero_le M, Segmentation.empty, s.cast (Nat.sub_zero M).symm, by simp⟩

theorem Segmentation.hasBoundaryAt_self {M : ℕ} (s : Segmentation M) : s.hasBoundaryAt M :=
  ⟨le_rfl, s, Segmentation.empty.cast (Nat.sub_self M).symm, by simp⟩

theorem Segmentation.hasBoundaryAt_cast {M K : ℕ} (h : M = K) (s : Segmentation M) (x : ℕ) :
    (s.cast h).hasBoundaryAt x ↔ s.hasBoundaryAt x := by
  subst h; rw [s.cast_rfl]

theorem Segmentation.not_hasBoundaryAt_single {M k : ℕ} (hM : 1 ≤ M) (hk1 : 1 ≤ k)
    (hkM : k < M) : ¬ (Segmentation.single M hM).hasBoundaryAt k := by
  rintro ⟨_, s₁, s₂, heq⟩
  simp only [Segmentation.parts_single] at heq
  rcases hp1 : s₁.parts with _ | ⟨a, as⟩
  · have hs1 := s₁.parts_sum; rw [hp1, List.sum_nil] at hs1; omega
  · rw [hp1, List.cons_append] at heq
    have hinj := List.cons.inj heq
    have ha : a = M := hinj.1.symm
    have hs1 := s₁.parts_sum; rw [hp1, List.sum_cons, ha] at hs1; omega

theorem Segmentation.hasBoundaryAt_append_le {M₁ M₂ k : ℕ} (s₁ : Segmentation M₁)
    (s₂ : Segmentation M₂) (hk : k ≤ M₁) :
    (s₁.append s₂).hasBoundaryAt k ↔ s₁.hasBoundaryAt k := by
  constructor
  · rintro ⟨_, r₁, r₂, heq⟩
    simp only [Segmentation.parts_append] at heq
    obtain ⟨mid, hm1, _, hm_pos, hm_sum⟩ := list_prefix_of_append_sum_le
      s₁.parts_pos r₁.parts_pos (by rw [r₁.parts_sum, s₁.parts_sum]; exact hk) heq
    exact ⟨hk, r₁, ⟨mid, hm_pos, by rw [s₁.parts_sum, r₁.parts_sum] at hm_sum; exact hm_sum⟩, hm1⟩
  · rintro ⟨_, a₁, a₂, ha⟩
    refine ⟨hk.trans (Nat.le_add_right M₁ M₂), a₁,
      (a₂.append s₂).cast (by omega), ?_⟩
    simp [ha, List.append_assoc]

theorem Segmentation.hasBoundaryAt_append_ge {M₁ M₂ k : ℕ} (s₁ : Segmentation M₁)
    (s₂ : Segmentation M₂) (hk1 : M₁ ≤ k) (hk2 : k ≤ M₁ + M₂) :
    (s₁.append s₂).hasBoundaryAt k ↔ s₂.hasBoundaryAt (k - M₁) := by
  constructor
  · rintro ⟨_, r₁, r₂, heq⟩
    simp only [Segmentation.parts_append] at heq
    obtain ⟨mid, hm1, hm2, hm_pos, hm_sum⟩ := list_prefix_of_append_sum_le
      r₁.parts_pos s₁.parts_pos (by rw [s₁.parts_sum, r₁.parts_sum]; exact hk1) heq.symm
    refine ⟨by omega, ⟨mid, hm_pos, by rw [r₁.parts_sum, s₁.parts_sum] at hm_sum; exact hm_sum⟩,
      r₂.cast (by omega), ?_⟩
    simpa using hm2.symm
  · rintro ⟨_, b₁, b₂, hb⟩
    refine ⟨hk2, (s₁.append b₁).cast (by omega), b₂.cast (by omega), ?_⟩
    simp [hb, List.append_assoc]

theorem head_part_of_segmentation {M : ℕ} (hM : 1 ≤ M) (s : Segmentation M) :
    ∃ (a : ℕ) (ha1 : 1 ≤ a) (haM : a ≤ M) (tail : Segmentation (M - a)),
      s = ((Segmentation.single a ha1).append tail).cast (Nat.add_sub_of_le haM) := by
  rcases hp : s.parts with _ | ⟨a, as⟩
  · have hs := s.parts_sum; rw [hp, List.sum_nil] at hs; omega
  · have ha1 : 1 ≤ a := s.parts_pos a (hp ▸ List.mem_cons_self)
    have hs := s.parts_sum; rw [hp, List.sum_cons] at hs
    have haM : a ≤ M := by omega
    let tail : Segmentation (M - a) :=
      ⟨as, fun m hm ↦ s.parts_pos m (hp ▸ List.mem_cons_of_mem a hm), by omega⟩
    exact ⟨a, ha1, haM, tail, Segmentation.ext (by simp [tail, hp])⟩

/-- Set of interior renewal boundaries `{1 ≤ k < M | s.hasBoundaryAt k}` of `s : Segmentation M`. -/
@[expose] def boundaryFinset {M : ℕ} (s : Segmentation M) : Finset ℕ :=
  (Finset.Ico 1 M).filter (fun k ↦ s.hasBoundaryAt k)

private lemma boundaryFinset_head_split {M a : ℕ} (ha1 : 1 ≤ a) (haM : a ≤ M)
    (tail : Segmentation (M - a)) :
    let s := ((Segmentation.single a ha1).append tail).cast (Nat.add_sub_of_le haM)
    (a = M → boundaryFinset s = ∅) ∧
    (a < M → a ∈ boundaryFinset s ∧ (∀ k ∈ boundaryFinset s, a ≤ k) ∧
      boundaryFinset tail = ((boundaryFinset s).filter (a < ·)).image (· - a)) := by
  intro s
  refine ⟨fun ha_eq ↦ ?_, fun ha_lt ↦ ?_⟩
  · subst ha_eq
    have h0 : tail = Segmentation.empty.cast (Nat.sub_self a).symm := by
      have he := (tail.cast (Nat.sub_self a)).eq_empty
      exact Segmentation.ext (by simpa using congrArg Segmentation.parts he)
    have hs_eq : s = Segmentation.single a ha1 := Segmentation.ext (by simp [s, h0])
    rw [hs_eq, boundaryFinset, Finset.filter_eq_empty_iff]
    intro k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    exact Segmentation.not_hasBoundaryAt_single ha1 hk1 hk2
  · have ha_mem : a ∈ boundaryFinset s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha1, ha_lt⟩, ?_⟩
      dsimp only [s]; rw [Segmentation.hasBoundaryAt_cast,
        Segmentation.hasBoundaryAt_append_ge _ _ le_rfl (by omega), Nat.sub_self]
      exact tail.hasBoundaryAt_zero
    have ha_min : ∀ k ∈ boundaryFinset s, a ≤ k := fun k hk ↦ by
      obtain ⟨hk_ico, hkb⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, _⟩ := Finset.mem_Ico.mp hk_ico
      by_contra hlt; push Not at hlt
      dsimp only [s] at hkb
      rw [Segmentation.hasBoundaryAt_cast,
        Segmentation.hasBoundaryAt_append_le _ _ hlt.le] at hkb
      exact Segmentation.not_hasBoundaryAt_single ha1 hk1 hlt hkb
    refine ⟨ha_mem, ha_min, ?_⟩
    ext y
    simp only [boundaryFinset, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hyb⟩
      refine ⟨a + y, ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩, Nat.add_sub_cancel_left a y⟩
      dsimp only [s]
      rw [Segmentation.hasBoundaryAt_cast,
        Segmentation.hasBoundaryAt_append_ge _ _ (Nat.le_add_right a y) (by omega),
        Nat.add_sub_cancel_left]
      exact hyb
    · rintro ⟨k, ⟨⟨⟨hk1, hk2⟩, hkb⟩, hka⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      dsimp only [s] at hkb
      rwa [Segmentation.hasBoundaryAt_cast,
        Segmentation.hasBoundaryAt_append_ge _ _ hka.le (by omega)] at hkb

/-- A segmentation `s : Segmentation M` is uniquely determined by its interior renewal boundary set
`boundaryFinset s`. -/
theorem boundaryFinset_injective {M : ℕ} : Function.Injective (boundaryFinset (M := M)) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro s₁ s₂ hbf
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact s₁.eq_empty.trans s₂.eq_empty.symm
    · obtain ⟨a₁, ha₁1, ha₁M, tail₁, rfl⟩ := head_part_of_segmentation hM s₁
      obtain ⟨a₂, ha₂1, ha₂M, tail₂, rfl⟩ := head_part_of_segmentation hM s₂
      obtain ⟨h1_eq, h1_lt⟩ := boundaryFinset_head_split ha₁1 ha₁M tail₁
      obtain ⟨h2_eq, h2_lt⟩ := boundaryFinset_head_split ha₂1 ha₂M tail₂
      rcases eq_or_lt_of_le ha₁M with rfl | hlt₁
      · rcases eq_or_lt_of_le ha₂M with rfl | hlt₂
        · have ht1 : tail₁ = tail₂ := by
            have e1 := congrArg Segmentation.parts (tail₁.cast (Nat.sub_self a₂)).eq_empty
            have e2 := congrArg Segmentation.parts (tail₂.cast (Nat.sub_self a₂)).eq_empty
            exact Segmentation.ext (by simpa using e1.trans e2.symm)
          rw [ht1]
        · have hmem := (h2_lt hlt₂).1
          rw [← hbf, h1_eq rfl] at hmem; simp at hmem
      · rcases eq_or_lt_of_le ha₂M with rfl | hlt₂
        · have hmem := (h1_lt hlt₁).1
          rw [hbf, h2_eq rfl] at hmem; simp at hmem
        · obtain ⟨hm1, hmin1, htail1⟩ := h1_lt hlt₁
          obtain ⟨hm2, hmin2, htail2⟩ := h2_lt hlt₂
          have ha_eq : a₁ = a₂ := le_antisymm (hmin1 a₂ (hbf.symm ▸ hm2)) (hmin2 a₁ (hbf ▸ hm1))
          subst ha_eq
          have ht_bf : boundaryFinset tail₁ = boundaryFinset tail₂ := by
            rw [htail1, htail2, hbf]
          have ht_eq : tail₁ = tail₂ := ih (M - a₁) (by omega) ht_bf
          rw [ht_eq]

/-- Set of global monomer indices `k ∈ [α, β)` that do NOT start a segment of `t` (`k - α > 0`
non-boundary). -/
@[expose] def nonBoundSet (α β : ℕ) (t : Segmentation (β - α)) : Finset ℕ :=
  (Finset.Ico α β).filter (fun k ↦ ¬ t.hasBoundaryAt (k - α))

theorem sum_elemBound_diff_Ico (q : ℕ) {N : ℕ} (b : OrdPartition N) {u v : ℕ}
    (huv : u ≤ v) :
    ∑ k ∈ Finset.Ico u v, (elemBound q b (k + 1) - elemBound q b k) =
      elemBound q b v - elemBound q b u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right u d), ih (Nat.le_add_right u d)]
    have h1 : elemBound q b u ≤ elemBound q b (u + d) := elemBound_mono q b (Nat.le_add_right u d)
    have h2 : elemBound q b (u + d) ≤ elemBound q b (u + d + 1) :=
      elemBound_mono q b (Nat.le_succ _)
    omega

/-- Universal non-boundary slack estimate: for `1 ≤ q`, `0 < C_q(γ)`, `α ≤ β ≤ N`, and any
`t : Segmentation (β - α)`, `‖cylSegWavefn q γ (voidSegment b α β) t‖²` is bounded by
`exp(-C_q(γ) ∑_{k ∈ nonBoundSet} (P_{k+1} - P_k) - (6/5) |nonBoundSet|)`. -/
theorem norm_sq_cylSegWavefn_le_exp_nonBoundary {q N : ℕ} (hq : 1 ≤ q)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N)
    {α β : ℕ} (hαβ : α ≤ β) (hβ : β ≤ N) (t : Segmentation (β - α)) :
    ‖cylSegWavefn q γ (voidSegment b α β hβ) t‖ ^ 2 ≤
      Real.exp (-cylDecayRate q γ *
          ((∑ k ∈ nonBoundSet α β t, (elemBound q b (k + 1) - elemBound q b k) : ℕ) : ℝ) -
        (6 / 5 : ℝ) * ((nonBoundSet α β t).card : ℝ)) := by
  suffices hall : ∀ (M : ℕ) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ N) (_hM : v - u = M)
      (s : Segmentation (v - u)),
      ‖cylSegWavefn q γ (voidSegment b u v hv) s‖ ^ 2 ≤
        Real.exp (-cylDecayRate q γ *
            ((∑ k ∈ nonBoundSet u v s, (elemBound q b (k + 1) - elemBound q b k) : ℕ) : ℝ) -
          (6 / 5 : ℝ) * ((nonBoundSet u v s).card : ℝ)) from
    hall (β - α) hαβ hβ rfl t
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro u v huv hv hM s
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · have huv_eq : u = v := by omega
      subst huv_eq
      have hs0 : s = Segmentation.empty.cast (Nat.sub_self u).symm := by
        have he := (s.cast (Nat.sub_self u)).eq_empty
        exact Segmentation.ext (by simpa using congrArg Segmentation.parts he)
      have hnb0 : nonBoundSet u u s = ∅ := by simp [nonBoundSet]
      have hnorm1 : ‖cylSegWavefn q γ (voidSegment b u u hv) s‖ ^ 2 = 1 := by
        rw [norm_sq_cylSegWavefn hq, hs0]; rfl
      rw [hnorm1, hnb0]; simp
    · have huv_lt : u < v := by omega
      have hvu_pos : 1 ≤ v - u := by omega
      obtain ⟨a, ha1, haM, tail, rfl⟩ := head_part_of_segmentation hvu_pos s
      have hsingle_case : ∀ {x y : ℕ} (hxy : x < y) (hy : y ≤ N),
          ‖cylSegWavefn q γ (voidSegment b x y hy) (Segmentation.single (y - x) (by omega))‖ ^ 2 ≤
            Real.exp (-cylDecayRate q γ *
                ((∑ k ∈ nonBoundSet x y (Segmentation.single (y - x) (by omega)),
                  (elemBound q b (k + 1) - elemBound q b k) : ℕ) : ℝ) -
              (6 / 5 : ℝ) *
                ((nonBoundSet x y (Segmentation.single (y - x) (by omega))).card : ℝ)) := by
        intro x y hxy hy
        have hnb_eq : nonBoundSet x y (Segmentation.single (y - x) (by omega)) =
            Finset.Ico (x + 1) y := by
          ext k; simp only [nonBoundSet, Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨hk1, hk2⟩, hnb⟩
            by_cases hkx : k = x
            · subst hkx; rw [Nat.sub_self] at hnb
              exact absurd (Segmentation.hasBoundaryAt_zero _) hnb
            · exact ⟨by omega, hk2⟩
          · rintro ⟨hk1, hk2⟩
            exact ⟨⟨by omega, hk2⟩,
              Segmentation.not_hasBoundaryAt_single (by omega) (by omega) (by omega)⟩
        rw [cylSegWavefn_single, hnb_eq, sum_elemBound_diff_Ico q b (by omega : x + 1 ≤ y),
          ← irredSegLen_voidSegment q b hxy hy, Nat.card_Ico]
        refine (norm_sq_cylIrredWavefn_universal_slack_le hq (by omega) hγ
          (voidSegment b x y hy)).trans_eq ?_
        congr 2
        have hcard_eq : y - (x + 1) = y - x - 1 := by omega
        rw [hcard_eq, Nat.cast_sub (by omega : 1 ≤ y - x), Nat.cast_one]
      rcases eq_or_lt_of_le haM with ha_eq | ha_lt
      · have hs_single : ((Segmentation.single a ha1).append tail).cast (Nat.add_sub_of_le haM) =
            Segmentation.single (v - u) hvu_pos := by
          have ht0 : tail = Segmentation.empty.cast (by omega) := by
            have he := (tail.cast (by omega : v - u - a = 0)).eq_empty
            exact Segmentation.ext (by simpa using congrArg Segmentation.parts he)
          exact Segmentation.ext (by simp [ht0, ha_eq])
        rw [hs_single]
        exact hsingle_case huv_lt hv
      · set mid := u + a
        have hum : u < mid := by omega
        have hmv : mid < v := by omega
        let s₁ : Segmentation (mid - u) := (Segmentation.single a ha1).cast (by omega)
        let s₂ : Segmentation (v - mid) := tail.cast (by omega)
        have hs_app : ((Segmentation.single a ha1).append tail).cast (Nat.add_sub_of_le haM) =
            (s₁.append s₂).cast (by omega) := Segmentation.ext (by simp [s₁, s₂])
        rw [hs_app, norm_sq_cylSegWavefn_voidSegment_append hq hum.le hmv.le hv γ b s₁ s₂]
        have hs₁_eq : s₁ = Segmentation.single (mid - u) (by omega) :=
          Segmentation.ext (by simp [s₁]; omega)
        have h1 := hs₁_eq ▸ hsingle_case hum (hmv.le.trans hv)
        have h2 := ih (v - mid) (by omega) hmv.le hv rfl s₂
        have hnb_union : nonBoundSet u v ((s₁.append s₂).cast (by omega)) =
            nonBoundSet u mid s₁ ∪ nonBoundSet mid v s₂ := by
          ext k
          simp only [nonBoundSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
            Segmentation.hasBoundaryAt_cast]
          by_cases hkm : k < mid
          · have hnr : ¬ (mid ≤ k ∧ k < v) := by omega
            simp only [hnr, false_and, or_false]
            by_cases hku : u ≤ k
            · rw [Segmentation.hasBoundaryAt_append_le s₁ s₂ (by omega : k - u ≤ mid - u)]
              exact ⟨fun ⟨⟨_, _⟩, h⟩ ↦ ⟨⟨hku, hkm⟩, h⟩,
                fun ⟨⟨_, _⟩, h⟩ ↦ ⟨⟨hku, hkm.trans hmv⟩, h⟩⟩
            · simp [hku]
          · have hge := not_lt.mp hkm
            have hnl : ¬ (u ≤ k ∧ k < mid) := by omega
            simp only [hnl, false_and, false_or]
            by_cases hkv : k < v
            · rw [Segmentation.hasBoundaryAt_append_ge s₁ s₂ (by omega : mid - u ≤ k - u)
                (by omega : k - u ≤ mid - u + (v - mid))]
              have hsub_eq : k - u - (mid - u) = k - mid := by omega
              rw [hsub_eq]
              exact ⟨fun ⟨_, h⟩ ↦ ⟨⟨hge, hkv⟩, h⟩,
                fun ⟨_, h⟩ ↦ ⟨⟨hum.le.trans hge, hkv⟩, h⟩⟩
            · simp [hkv]
        have hdisj : Disjoint (nonBoundSet u mid s₁) (nonBoundSet mid v s₂) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk1).1).2
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk2).1).1
            omega
        calc ‖cylSegWavefn q γ (voidSegment b u mid _) s₁‖ ^ 2 *
                ‖cylSegWavefn q γ (voidSegment b mid v hv) s₂‖ ^ 2
            ≤ Real.exp (-cylDecayRate q γ *
                  ((∑ k ∈ nonBoundSet u mid s₁,
                    (elemBound q b (k + 1) - elemBound q b k) : ℕ) : ℝ) -
                (6 / 5 : ℝ) * ((nonBoundSet u mid s₁).card : ℝ)) *
              Real.exp (-cylDecayRate q γ *
                  ((∑ k ∈ nonBoundSet mid v s₂,
                    (elemBound q b (k + 1) - elemBound q b k) : ℕ) : ℝ) -
                (6 / 5 : ℝ) * ((nonBoundSet mid v s₂).card : ℝ)) :=
              mul_le_mul h1 h2 (sq_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (-cylDecayRate q γ *
                  ((∑ k ∈ nonBoundSet u v ((s₁.append s₂).cast (by omega)),
                    (elemBound q b (k + 1) - elemBound q b k) : ℕ) : ℝ) -
                (6 / 5 : ℝ) *
                  ((nonBoundSet u v ((s₁.append s₂).cast (by omega))).card : ℝ)) := by
              rw [← Real.exp_add, hnb_union, Finset.sum_union hdisj,
                Finset.card_union_of_disjoint hdisj]
              push_cast; congr 1; ring

end BoundarySlack

/-! ### 3. Unified Interlacing Contraction (`3 * exp(-6/5) ≤ 1`) -/

section InterlacingContraction

/-- Unified contraction bound for pairs `(t₁, t₂)` on `[α₁, β₁)` and `[α₂, β₂)` whose interior
boundaries lie inside `S = Ico (n + 1) m`, are disjoint on `S`, and whose non-boundaries cover both
`n` and `m`. -/
theorem sum_disjoint_boundary_pairs_le {q N : ℕ} (hq : 1 ≤ q)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N)
    {n m α₁ β₁ α₂ β₂ : ℕ} (hnm : n < m) (hmN : m < N)
    (hα₁ : α₁ ≤ n) (hβ₁ : m ≤ β₁) (hβ₁N : β₁ ≤ N)
    (hα₂ : α₂ ≤ n) (hβ₂ : m ≤ β₂) (hβ₂N : β₂ ≤ N)
    (P : Segmentation (β₁ - α₁) × Segmentation (β₂ - α₂) → Prop) [DecidablePred P]
    (hP_out₁ : ∀ p, P p → ∀ k ∈ Finset.Ico (α₁ + 1) β₁,
      k ∉ Finset.Ico (n + 1) m → ¬ p.1.hasBoundaryAt (k - α₁))
    (hP_out₂ : ∀ p, P p → ∀ k ∈ Finset.Ico (α₂ + 1) β₂,
      k ∉ Finset.Ico (n + 1) m → ¬ p.2.hasBoundaryAt (k - α₂))
    (hP_disj : ∀ p, P p → ∀ k ∈ Finset.Ico (n + 1) m,
      ¬ (p.1.hasBoundaryAt (k - α₁) ∧ p.2.hasBoundaryAt (k - α₂)))
    (hP_n : ∀ p, P p → n ∈ nonBoundSet α₁ β₁ p.1 ∪ nonBoundSet α₂ β₂ p.2)
    (hP_m : ∀ p, P p → m ∈ nonBoundSet α₁ β₁ p.1 ∪ nonBoundSet α₂ β₂ p.2) :
    ∑ p ∈ Finset.univ.filter P,
        ‖cylSegWavefn q γ (voidSegment b α₁ β₁ hβ₁N) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b α₂ β₂ hβ₂N) p.2‖ ^ 2 ≤
      Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) := by
  set S := Finset.Ico (n + 1) m
  let filt := Finset.univ.filter P
  have hterm : ∀ p ∈ filt,
      ‖cylSegWavefn q γ (voidSegment b α₁ β₁ hβ₁N) p.1‖ ^ 2 *
          ‖cylSegWavefn q γ (voidSegment b α₂ β₂ hβ₂N) p.2‖ ^ 2 ≤
        Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ) -
          (6 / 5 : ℝ) * (S.card : ℝ)) := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    have hcov : Finset.Ico n (m + 1) ⊆ nonBoundSet α₁ β₁ p.1 ∪ nonBoundSet α₂ β₂ p.2 := by
      intro k hk
      obtain ⟨hkn, hkm1⟩ := Finset.mem_Ico.mp hk
      rcases eq_or_lt_of_le hkn with rfl | hgt_n
      · exact hP_n p hpP
      · rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hlt_m
        · exact hP_m p hpP
        · have hkS : k ∈ S := Finset.mem_Ico.mpr ⟨hgt_n, hlt_m⟩
          have hnot := hP_disj p hpP k hkS
          rw [Finset.mem_union, nonBoundSet, nonBoundSet, Finset.mem_filter, Finset.mem_filter,
            Finset.mem_Ico, Finset.mem_Ico]
          by_cases hb1 : p.1.hasBoundaryAt (k - α₁)
          · right; exact ⟨⟨by omega, by omega⟩, fun hb2 ↦ hnot ⟨hb1, hb2⟩⟩
          · left; exact ⟨⟨by omega, by omega⟩, hb1⟩
    have hlen_sum : elemBound q b (m + 1) - elemBound q b n ≤
        (∑ k ∈ nonBoundSet α₁ β₁ p.1, (elemBound q b (k + 1) - elemBound q b k)) +
          ∑ k ∈ nonBoundSet α₂ β₂ p.2, (elemBound q b (k + 1) - elemBound q b k) := by
      rw [← sum_elemBound_diff_Ico q b (by omega : n ≤ m + 1)]
      refine (Finset.sum_le_sum_of_subset hcov).trans ?_
      have hun := Finset.sum_union_inter (s₁ := nonBoundSet α₁ β₁ p.1)
        (s₂ := nonBoundSet α₂ β₂ p.2) (f := fun k ↦ elemBound q b (k + 1) - elemBound q b k)
      omega
    have hS_cov : S ⊆ (nonBoundSet α₁ β₁ p.1 ∩ S) ∪ (nonBoundSet α₂ β₂ p.2 ∩ S) := by
      intro k hkS
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hkS
      have hnot := hP_disj p hpP k hkS
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
      by_cases hb1 : p.1.hasBoundaryAt (k - α₁)
      · right; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          fun hb2 ↦ hnot ⟨hb1, hb2⟩⟩, hkS⟩
      · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hb1⟩, hkS⟩
    have hcard_sum : S.card ≤ (nonBoundSet α₁ β₁ p.1).card + (nonBoundSet α₂ β₂ p.2).card := by
      calc S.card
          ≤ ((nonBoundSet α₁ β₁ p.1 ∩ S) ∪ (nonBoundSet α₂ β₂ p.2 ∩ S)).card :=
            Finset.card_le_card hS_cov
        _ ≤ (nonBoundSet α₁ β₁ p.1 ∩ S).card + (nonBoundSet α₂ β₂ p.2 ∩ S).card :=
            Finset.card_union_le _ _
        _ ≤ (nonBoundSet α₁ β₁ p.1).card + (nonBoundSet α₂ β₂ p.2).card :=
            add_le_add (Finset.card_le_card Finset.inter_subset_left)
              (Finset.card_le_card Finset.inter_subset_left)
    have hb1 := norm_sq_cylSegWavefn_le_exp_nonBoundary hq hγ b (by omega) hβ₁N p.1
    have hb2 := norm_sq_cylSegWavefn_le_exp_nonBoundary hq hγ b (by omega) hβ₂N p.2
    refine (mul_le_mul hb1 hb2 (sq_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlenR : ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ) ≤
        ((∑ k ∈ nonBoundSet α₁ β₁ p.1, (elemBound q b (k + 1) - elemBound q b k) : ℕ) : ℝ) +
          ((∑ k ∈ nonBoundSet α₂ β₂ p.2, (elemBound q b (k + 1) - elemBound q b k) : ℕ) : ℝ) := by
      exact_mod_cast hlen_sum
    have hcardR : (S.card : ℝ) ≤
        ((nonBoundSet α₁ β₁ p.1).card : ℝ) + ((nonBoundSet α₂ β₂ p.2).card : ℝ) := by
      exact_mod_cast hcard_sum
    nlinarith
  let code (p : { x // x ∈ filt }) : S → Fin 3 := fun k ↦
    if p.1.1.hasBoundaryAt (k.1 - α₁) then 0
    else if p.1.2.hasBoundaryAt (k.1 - α₂) then 1 else 2
  have hinj : Function.Injective code := by
    intro p₁ p₂ hc
    have hp₁ := (Finset.mem_filter.mp p₁.2).2
    have hp₂ := (Finset.mem_filter.mp p₂.2).2
    have hbf₁ : boundaryFinset p₁.1.1 = boundaryFinset p₂.1.1 := by
      ext y; simp only [boundaryFinset, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun ⟨hy, hb⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hb⟩ ↦ ⟨hy, ?_⟩⟩
      · have hk_in : α₁ + y ∈ Finset.Ico (α₁ + 1) β₁ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hsub : α₁ + y - α₁ = y := Nat.add_sub_cancel_left α₁ y
        by_cases hkS : α₁ + y ∈ S
        · have hcx := congrFun hc ⟨α₁ + y, hkS⟩
          dsimp only [code] at hcx; simp only [hsub, hb, ↓reduceIte] at hcx
          by_contra hnb; simp only [hnb, ↓reduceIte] at hcx; split_ifs at hcx <;> contradiction
        · exact absurd (by rwa [hsub]) (hP_out₁ p₁.1 hp₁ _ hk_in hkS)
      · have hk_in : α₁ + y ∈ Finset.Ico (α₁ + 1) β₁ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hsub : α₁ + y - α₁ = y := Nat.add_sub_cancel_left α₁ y
        by_cases hkS : α₁ + y ∈ S
        · have hcx := congrFun hc ⟨α₁ + y, hkS⟩
          dsimp only [code] at hcx; simp only [hsub, hb, ↓reduceIte] at hcx
          by_contra hnb; simp only [hnb, ↓reduceIte] at hcx; split_ifs at hcx <;> contradiction
        · exact absurd (by rwa [hsub]) (hP_out₁ p₂.1 hp₂ _ hk_in hkS)
    have heq₁ : p₁.1.1 = p₂.1.1 := boundaryFinset_injective hbf₁
    have hbf₂ : boundaryFinset p₁.1.2 = boundaryFinset p₂.1.2 := by
      ext y; simp only [boundaryFinset, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun ⟨hy, hb⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hb⟩ ↦ ⟨hy, ?_⟩⟩
      · have hk_in : α₂ + y ∈ Finset.Ico (α₂ + 1) β₂ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hsub : α₂ + y - α₂ = y := Nat.add_sub_cancel_left α₂ y
        by_cases hkS : α₂ + y ∈ S
        · have hcx := congrFun hc ⟨α₂ + y, hkS⟩
          have hnb₁ : ¬ p₁.1.1.hasBoundaryAt (α₂ + y - α₁) := fun hb1 ↦
            hP_disj p₁.1 hp₁ (α₂ + y) hkS ⟨hb1, by rwa [hsub]⟩
          have hnb₂ : ¬ p₂.1.1.hasBoundaryAt (α₂ + y - α₁) := heq₁ ▸ hnb₁
          dsimp only [code] at hcx
          simp only [hnb₁, hnb₂, hsub, hb, ↓reduceIte] at hcx
          by_contra hnb; simp only [hnb, ↓reduceIte] at hcx; contradiction
        · exact absurd (by rwa [hsub]) (hP_out₂ p₁.1 hp₁ _ hk_in hkS)
      · have hk_in : α₂ + y ∈ Finset.Ico (α₂ + 1) β₂ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hsub : α₂ + y - α₂ = y := Nat.add_sub_cancel_left α₂ y
        by_cases hkS : α₂ + y ∈ S
        · have hcx := congrFun hc ⟨α₂ + y, hkS⟩
          have hnb₂ : ¬ p₂.1.1.hasBoundaryAt (α₂ + y - α₁) := fun hb1 ↦
            hP_disj p₂.1 hp₂ (α₂ + y) hkS ⟨hb1, by rwa [hsub]⟩
          have hnb₁ : ¬ p₁.1.1.hasBoundaryAt (α₂ + y - α₁) := heq₁.symm ▸ hnb₂
          dsimp only [code] at hcx
          simp only [hnb₁, hnb₂, hsub, hb, ↓reduceIte] at hcx
          by_contra hnb; simp only [hnb, ↓reduceIte] at hcx; contradiction
        · exact absurd (by rwa [hsub]) (hP_out₂ p₂.1 hp₂ _ hk_in hkS)
    exact Subtype.ext (Prod.ext heq₁ (boundaryFinset_injective hbf₂))
  have hcard_filt : (filt.card : ℝ) ≤ (3 : ℝ) ^ S.card := by
    have hnat : filt.card ≤ 3 ^ S.card := by
      rw [← Fintype.card_coe filt]
      exact (Fintype.card_le_of_injective code hinj).trans_eq (by simp)
    exact_mod_cast hnat
  have hslack_le1 : (3 : ℝ) ^ S.card * Real.exp (-(6 / 5 : ℝ) * (S.card : ℝ)) ≤ 1 := by
    have heq_pow : (3 : ℝ) ^ S.card * Real.exp (-(6 / 5 : ℝ) * (S.card : ℝ)) =
        (3 * Real.exp (-(6 / 5 : ℝ))) ^ S.card := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [heq_pow]
    exact pow_le_one₀ (by positivity) three_mul_exp_neg_six_fifths_le_one
  calc ∑ p ∈ filt,
          ‖cylSegWavefn q γ (voidSegment b α₁ β₁ hβ₁N) p.1‖ ^ 2 *
            ‖cylSegWavefn q γ (voidSegment b α₂ β₂ hβ₂N) p.2‖ ^ 2
      ≤ ∑ _p ∈ filt,
          Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ) -
            (6 / 5 : ℝ) * (S.card : ℝ)) := Finset.sum_le_sum hterm
    _ = (filt.card : ℝ) *
          (Real.exp (-(6 / 5 : ℝ) * (S.card : ℝ)) *
            Real.exp (-cylDecayRate q γ *
              ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, sub_eq_add_neg, Real.exp_add]
        congr 1; rw [mul_comm]; congr 2; ring
    _ ≤ ((3 : ℝ) ^ S.card * Real.exp (-(6 / 5 : ℝ) * (S.card : ℝ))) *
          Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard_filt (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ 1 *
          Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hslack_le1 (Real.exp_pos _).le
    _ = Real.exp (-cylDecayRate q γ * ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) :=
        one_mul _

end InterlacingContraction

end Papers.arxiv_2601_12165

end
