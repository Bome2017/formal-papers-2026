module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.FiniteChecker

/-!
# Finite Witness Shard `6` of `8` for `h = 8` (`n = 23`)

This module verifies top-`3`-bit shard `6` (`highMask 20 S = 6291456`) for `PropertyK1`,
`PropertyK2`, and `(appendixFamily 8 3 470000).card` on `Fin 23`.

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8_shard6`
- `Papers.arxiv_2604_24412.propertyK2_h8_shard6`
- `Papers.arxiv_2604_24412.card_h8_shard6`

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): `h = 8` exhaustive verification, shard `6`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

private theorem propertyK1_h8_shard6_l0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 6291456 = true := by decide

private theorem propertyK1_h8_shard6_l1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 6356992 = true := by decide

private theorem propertyK1_h8_shard6_l2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 6422528 = true := by decide

private theorem propertyK1_h8_shard6_l3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 6488064 = true := by decide

private theorem propertyK1_h8_shard6_l4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 6553600 = true := by decide

private theorem propertyK1_h8_shard6_l5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 6619136 = true := by decide

private theorem propertyK1_h8_shard6_l6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 6684672 = true := by decide

private theorem propertyK1_h8_shard6_l7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 6750208 = true := by decide

private theorem propertyK1_h8_shard6_l8 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 6815744 = true := by decide

private theorem propertyK1_h8_shard6_l9 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 6881280 = true := by decide

private theorem propertyK1_h8_shard6_l10 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 6946816 = true := by decide

private theorem propertyK1_h8_shard6_l11 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 7012352 = true := by decide

private theorem propertyK1_h8_shard6_l12 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 7077888 = true := by decide

private theorem propertyK1_h8_shard6_l13 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 7143424 = true := by decide

private theorem propertyK1_h8_shard6_l14 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 7208960 = true := by decide

private theorem propertyK1_h8_shard6_l15 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 1 7274496 = true := by decide

/-- Shard `6` of `PropertyK1` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK1_h8_shard6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 20 5 6291456 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK1_h8_shard6_l0
    propertyK1_h8_shard6_l1) (recAll_step propertyK1_h8_shard6_l2 propertyK1_h8_shard6_l3))
    (recAll_step (recAll_step propertyK1_h8_shard6_l4 propertyK1_h8_shard6_l5) (recAll_step
    propertyK1_h8_shard6_l6 propertyK1_h8_shard6_l7))) (recAll_step (recAll_step (recAll_step
    propertyK1_h8_shard6_l8 propertyK1_h8_shard6_l9) (recAll_step propertyK1_h8_shard6_l10
    propertyK1_h8_shard6_l11)) (recAll_step (recAll_step propertyK1_h8_shard6_l12
    propertyK1_h8_shard6_l13) (recAll_step propertyK1_h8_shard6_l14 propertyK1_h8_shard6_l15))))

private theorem propertyK2_h8_shard6_l0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 14 6291456 = true := by decide

private theorem propertyK2_h8_shard6_l1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 6324224 = true := by decide

private theorem propertyK2_h8_shard6_l2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 6356992 = true := by decide

private theorem propertyK2_h8_shard6_l3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6389760 = true := by decide

private theorem propertyK2_h8_shard6_l4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 6422528 = true := by decide

private theorem propertyK2_h8_shard6_l5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6455296 = true := by decide

private theorem propertyK2_h8_shard6_l6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6488064 = true := by decide

private theorem propertyK2_h8_shard6_l7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6520832 = true := by decide

private theorem propertyK2_h8_shard6_l8 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 6553600 = true := by decide

private theorem propertyK2_h8_shard6_l9 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6586368 = true := by decide

private theorem propertyK2_h8_shard6_l10 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6619136 = true := by decide

private theorem propertyK2_h8_shard6_l11 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6651904 = true := by decide

private theorem propertyK2_h8_shard6_l12 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6684672 = true := by decide

private theorem propertyK2_h8_shard6_l13 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6717440 = true := by decide

private theorem propertyK2_h8_shard6_l14 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6750208 = true := by decide

private theorem propertyK2_h8_shard6_l15 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 6782976 = true := by decide

private theorem propertyK2_h8_shard6_l16 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 6815744 = true := by decide

private theorem propertyK2_h8_shard6_l17 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6848512 = true := by decide

private theorem propertyK2_h8_shard6_l18 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6881280 = true := by decide

private theorem propertyK2_h8_shard6_l19 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6914048 = true := by decide

private theorem propertyK2_h8_shard6_l20 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6946816 = true := by decide

private theorem propertyK2_h8_shard6_l21 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6979584 = true := by decide

private theorem propertyK2_h8_shard6_l22 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 7012352 = true := by decide

private theorem propertyK2_h8_shard6_l23 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 7045120 = true := by decide

private theorem propertyK2_h8_shard6_l24 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 7077888 = true := by decide

private theorem propertyK2_h8_shard6_l25 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 7110656 = true := by decide

private theorem propertyK2_h8_shard6_l26 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 7143424 = true := by decide

private theorem propertyK2_h8_shard6_l27 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 7176192 = true := by decide

private theorem propertyK2_h8_shard6_l28 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 7208960 = true := by decide

private theorem propertyK2_h8_shard6_l29 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 7241728 = true := by decide

private theorem propertyK2_h8_shard6_l30 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 7274496 = true := by decide

private theorem propertyK2_h8_shard6_l31 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 9 7307264 = true := by decide

/-- Shard `6` of `PropertyK2` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK2_h8_shard6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 20 14 6291456 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard6_l0
    propertyK2_h8_shard6_l1) (recAll_step propertyK2_h8_shard6_l2 propertyK2_h8_shard6_l3))
    (recAll_step (recAll_step propertyK2_h8_shard6_l4 propertyK2_h8_shard6_l5) (recAll_step
    propertyK2_h8_shard6_l6 propertyK2_h8_shard6_l7))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard6_l8 propertyK2_h8_shard6_l9) (recAll_step propertyK2_h8_shard6_l10
    propertyK2_h8_shard6_l11)) (recAll_step (recAll_step propertyK2_h8_shard6_l12
    propertyK2_h8_shard6_l13) (recAll_step propertyK2_h8_shard6_l14 propertyK2_h8_shard6_l15))))
    (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard6_l16
    propertyK2_h8_shard6_l17) (recAll_step propertyK2_h8_shard6_l18 propertyK2_h8_shard6_l19))
    (recAll_step (recAll_step propertyK2_h8_shard6_l20 propertyK2_h8_shard6_l21) (recAll_step
    propertyK2_h8_shard6_l22 propertyK2_h8_shard6_l23))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard6_l24 propertyK2_h8_shard6_l25) (recAll_step propertyK2_h8_shard6_l26
    propertyK2_h8_shard6_l27)) (recAll_step (recAll_step propertyK2_h8_shard6_l28
    propertyK2_h8_shard6_l29) (recAll_step propertyK2_h8_shard6_l30 propertyK2_h8_shard6_l31)))))

private theorem card_h8_shard6_l0 :
    recCount (appendixMaskMem 3 470000) 16 6 6291456 = 3764 := by decide

private theorem card_h8_shard6_l1 :
    recCount (appendixMaskMem 3 470000) 16 5 6356992 = 2081 := by decide

private theorem card_h8_shard6_l2 :
    recCount (appendixMaskMem 3 470000) 16 5 6422528 = 2038 := by decide

private theorem card_h8_shard6_l3 :
    recCount (appendixMaskMem 3 470000) 16 4 6488064 = 865 := by decide

private theorem card_h8_shard6_l4 :
    recCount (appendixMaskMem 3 470000) 16 5 6553600 = 2054 := by decide

private theorem card_h8_shard6_l5 :
    recCount (appendixMaskMem 3 470000) 16 4 6619136 = 826 := by decide

private theorem card_h8_shard6_l6 :
    recCount (appendixMaskMem 3 470000) 16 4 6684672 = 845 := by decide

private theorem card_h8_shard6_l7 :
    recCount (appendixMaskMem 3 470000) 16 3 6750208 = 262 := by decide

private theorem card_h8_shard6_l8 :
    recCount (appendixMaskMem 3 470000) 16 5 6815744 = 2084 := by decide

private theorem card_h8_shard6_l9 :
    recCount (appendixMaskMem 3 470000) 16 4 6881280 = 876 := by decide

private theorem card_h8_shard6_l10 :
    recCount (appendixMaskMem 3 470000) 16 4 6946816 = 863 := by decide

private theorem card_h8_shard6_l11 :
    recCount (appendixMaskMem 3 470000) 16 3 7012352 = 258 := by decide

private theorem card_h8_shard6_l12 :
    recCount (appendixMaskMem 3 470000) 16 4 7077888 = 852 := by decide

private theorem card_h8_shard6_l13 :
    recCount (appendixMaskMem 3 470000) 16 3 7143424 = 270 := by decide

private theorem card_h8_shard6_l14 :
    recCount (appendixMaskMem 3 470000) 16 3 7208960 = 251 := by decide

private theorem card_h8_shard6_l15 :
    recCount (appendixMaskMem 3 470000) 16 2 7274496 = 58 := by decide

/-- Shard `6` subset count (`18247`) for `appendixFamily 8 3 470000`. -/
theorem card_h8_shard6 :
    recCount (appendixMaskMem 3 470000) 20 6 6291456 = 18247 :=
  (recCount_step (recCount_step (recCount_step (recCount_step card_h8_shard6_l0 card_h8_shard6_l1
    rfl) (recCount_step card_h8_shard6_l2 card_h8_shard6_l3 rfl) rfl) (recCount_step
    (recCount_step card_h8_shard6_l4 card_h8_shard6_l5 rfl) (recCount_step card_h8_shard6_l6
    card_h8_shard6_l7 rfl) rfl) rfl) (recCount_step (recCount_step (recCount_step
    card_h8_shard6_l8 card_h8_shard6_l9 rfl) (recCount_step card_h8_shard6_l10 card_h8_shard6_l11
    rfl) rfl) (recCount_step (recCount_step card_h8_shard6_l12 card_h8_shard6_l13 rfl)
    (recCount_step card_h8_shard6_l14 card_h8_shard6_l15 rfl) rfl) rfl) rfl)

end Papers.arxiv_2604_24412

end
