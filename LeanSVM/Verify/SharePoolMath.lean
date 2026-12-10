/-
  LeanSVM.Verify.SharePoolMath
  Generic Virtual-Offset ERC-4626 Share-Pool Conservation, Directed-Rounding,
  Donation-Lock, Interleaved-External-Step Cash-Floor, and Delayed-Exit Receipt Theory:
    1. Pure `Nat` virtual-offset ERC-4626 pricing (`PoolConfig` with `vShares`, `vAssets`):
       `mintShares` (floor), `redeemAssets` (floor), `burnSharesForAssets` (ceil),
       `assetsForMintCeil` (ceil), complete roundtrip anti-extraction, ratio non-dilution,
       Galois equivalence, and first-depositor donation/inflation bounds.
    2. `UInt64` checked share-pool primitives (`mintShares64`, `redeemAssets64`,
       `burnSharesForAssets64`) via `LeanSVM.Verify.TypedMath` (`mulDivFloor64` /
       `mulDivCeil64`) with exact `u64_no_overflow_iff` bridges and compiled roundtrip.
    3. Generic interleaved `SharePoolStep` & `SharePoolTrace` (`PoolState` + external
       step relation `Ext`), proving `trace_ratio_monotone`, `trace_ratio_floor_preserved`,
       `late_depositor_cash_floor` (exact general + loss-bounded cash recovery floors),
       `pool_solvent_invariant`, and exact `PoolLedgerTrace` asset conservation.
    4. Generic delayed-exit & cooldown receipt theory (`ExitReceipt`): `onDeposit`,
       `onRequestExit`, `onCancelExit`, `onExecuteExit`, `no_same_slot_sandwich`,
       `reward_window_capped`, `exit_burn_le_pending`, `receipt_inv_preserved`, and
       `cappedExitPayout` upside-cap / downside-loss-absorption theorems.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  zero `sorry`, zero `bv_decide`, zero `native_decide`, zero heartbeat bumps, zero warnings.
-/
import LeanSVM.Verify.SharePool
import LeanSVM.Verify.TypedMath
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.SharePoolMath

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.MathAuto

/-! ### 1. Pure `Nat` Virtual-Offset Share Pricing (`PoolConfig`) -/

/-- Virtual-offset configuration `(vShares, vAssets)` for ERC-4626 style share pools.
    `PoolConfig.standard` sets `vShares = 1, vAssets = 1`; `PoolConfig.unoffset` sets
    `0, 0` (matching raw `SharePool.sharesOf` / `SharePool.redemptionOf`). -/
structure PoolConfig where
  vShares : Nat
  vAssets : Nat
  deriving DecidableEq, Repr

namespace PoolConfig

/-- Standard 1:1 virtual-offset configuration (`vShares = 1, vAssets = 1`). -/
def standard : PoolConfig := ⟨1, 1⟩

/-- Un-offset configuration (`vShares = 0, vAssets = 0`). -/
def unoffset : PoolConfig := ⟨0, 0⟩

/-- Effective virtual + real shares: `totalShares + cfg.vShares`. -/
@[inline] def effShares (cfg : PoolConfig) (totalShares : Nat) : Nat :=
  totalShares + cfg.vShares

/-- Effective virtual + real assets: `totalAssets + cfg.vAssets`. -/
@[inline] def effAssets (cfg : PoolConfig) (totalAssets : Nat) : Nat :=
  totalAssets + cfg.vAssets

/-- Both virtual offsets are strictly positive. -/
def pos (cfg : PoolConfig) : Prop :=
  0 < cfg.vShares ∧ 0 < cfg.vAssets

end PoolConfig

/-- Floored shares minted on depositing `assets` into `(totalShares, totalAssets)`:
    `⌊assets * (totalShares + vShares) / (totalAssets + vAssets)⌋`. -/
def mintShares (cfg : PoolConfig) (assets totalShares totalAssets : Nat) : Nat :=
  assets * (totalShares + cfg.vShares) / (totalAssets + cfg.vAssets)

/-- Floored assets redeemed when burning `shares` from `(totalShares, totalAssets)`:
    `⌊shares * (totalAssets + vAssets) / (totalShares + vShares)⌋`. -/
def redeemAssets (cfg : PoolConfig) (shares totalShares totalAssets : Nat) : Nat :=
  shares * (totalAssets + cfg.vAssets) / (totalShares + cfg.vShares)

/-- Ceiled shares burned to withdraw `assets` from `(totalShares, totalAssets)`:
    `⌈assets * (totalShares + vShares) / (totalAssets + vAssets)⌉`. -/
def burnSharesForAssets (cfg : PoolConfig) (assets totalShares totalAssets : Nat) : Nat :=
  (assets * (totalShares + cfg.vShares) + (totalAssets + cfg.vAssets) - 1) /
    (totalAssets + cfg.vAssets)

/-- Ceiled assets required to mint exact `shares` in `(totalShares, totalAssets)`:
    `⌈shares * (totalAssets + vAssets) / (totalShares + vShares)⌉`. -/
def assetsForMintCeil (cfg : PoolConfig) (shares totalShares totalAssets : Nat) : Nat :=
  (shares * (totalAssets + cfg.vAssets) + (totalShares + cfg.vShares) - 1) /
    (totalShares + cfg.vShares)

theorem mintShares_eq_sharesOf (cfg : PoolConfig) (a S A : Nat) :
    mintShares cfg a S A = SharePool.sharesOf a (S + cfg.vShares) (A + cfg.vAssets) := rfl

theorem redeemAssets_eq_redemptionOf (cfg : PoolConfig) (sh S A : Nat) :
    redeemAssets cfg sh S A =
      SharePool.redemptionOf sh (S + cfg.vShares) (A + cfg.vAssets) := rfl

theorem burnSharesForAssets_eq_ceilMulDiv (cfg : PoolConfig) (a S A : Nat) :
    burnSharesForAssets cfg a S A =
      ceilMulDiv a (S + cfg.vShares) (A + cfg.vAssets) := rfl

theorem assetsForMintCeil_eq_ceilMulDiv (cfg : PoolConfig) (sh S A : Nat) :
    assetsForMintCeil cfg sh S A =
      ceilMulDiv sh (A + cfg.vAssets) (S + cfg.vShares) := rfl

@[simp] theorem mintShares_zero_assets (cfg : PoolConfig) (S A : Nat) :
    mintShares cfg 0 S A = 0 := by simp [mintShares]

@[simp] theorem redeemAssets_zero_shares (cfg : PoolConfig) (S A : Nat) :
    redeemAssets cfg 0 S A = 0 := by simp [redeemAssets]

@[simp] theorem burnSharesForAssets_zero_assets (cfg : PoolConfig) (S A : Nat) :
    burnSharesForAssets cfg 0 S A = 0 := by
  unfold burnSharesForAssets
  cases h : A + cfg.vAssets with
  | zero => simp
  | succ d => exact Nat.div_eq_of_lt (by omega)

@[simp] theorem assetsForMintCeil_zero_shares (cfg : PoolConfig) (S A : Nat) :
    assetsForMintCeil cfg 0 S A = 0 := by
  unfold assetsForMintCeil
  cases h : S + cfg.vShares with
  | zero => simp
  | succ d => exact Nat.div_eq_of_lt (by omega)

theorem mintShares_mono_assets (cfg : PoolConfig) {a₁ a₂ S A : Nat} (h : a₁ ≤ a₂) :
    mintShares cfg a₁ S A ≤ mintShares cfg a₂ S A :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem redeemAssets_mono_shares (cfg : PoolConfig) {sh₁ sh₂ S A : Nat} (h : sh₁ ≤ sh₂) :
    redeemAssets cfg sh₁ S A ≤ redeemAssets cfg sh₂ S A :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem redeemAssets_mono_assets (cfg : PoolConfig) {sh S A₁ A₂ : Nat} (h : A₁ ≤ A₂) :
    redeemAssets cfg sh S A₁ ≤ redeemAssets cfg sh S A₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

theorem burnSharesForAssets_mono_assets (cfg : PoolConfig) {a₁ a₂ S A : Nat} (h : a₁ ≤ a₂) :
    burnSharesForAssets cfg a₁ S A ≤ burnSharesForAssets cfg a₂ S A :=
  ceilMulDiv_mono_left h

theorem mintShares_le_burnSharesForAssets (cfg : PoolConfig) (a S A : Nat) :
    mintShares cfg a S A ≤ burnSharesForAssets cfg a S A := by
  cases h : A + cfg.vAssets with
  | zero => simp [mintShares, burnSharesForAssets, h]
  | succ d => exact floorMulDiv_le_ceilMulDiv a (S + cfg.vShares) (A + cfg.vAssets) (by omega)

theorem burnSharesForAssets_le_mintShares_add_one (cfg : PoolConfig) (a S A : Nat)
    (hA : 0 < A + cfg.vAssets) :
    burnSharesForAssets cfg a S A ≤ mintShares cfg a S A + 1 :=
  (ceilMulDiv_sub_floorMulDiv_le_one a (S + cfg.vShares) (A + cfg.vAssets) hA).2

theorem redeemAssets_le_assetsForMintCeil (cfg : PoolConfig) (sh S A : Nat) :
    redeemAssets cfg sh S A ≤ assetsForMintCeil cfg sh S A := by
  cases h : S + cfg.vShares with
  | zero => simp [redeemAssets, assetsForMintCeil, h]
  | succ d => exact floorMulDiv_le_ceilMulDiv sh (A + cfg.vAssets) (S + cfg.vShares) (by omega)

theorem mintShares_mul_le (cfg : PoolConfig) (a S A : Nat) :
    mintShares cfg a S A * (A + cfg.vAssets) ≤ a * (S + cfg.vShares) :=
  Nat.div_mul_le_self _ _

theorem mintShares_exact_sandwich (cfg : PoolConfig) (a S A : Nat)
    (hA : 0 < A + cfg.vAssets) :
    mintShares cfg a S A * (A + cfg.vAssets) ≤ a * (S + cfg.vShares) ∧
    a * (S + cfg.vShares) < (mintShares cfg a S A + 1) * (A + cfg.vAssets) :=
  floorMulDiv_exact_sandwich a (S + cfg.vShares) (A + cfg.vAssets) hA

theorem redeemAssets_mul_le (cfg : PoolConfig) (sh S A : Nat) :
    redeemAssets cfg sh S A * (S + cfg.vShares) ≤ sh * (A + cfg.vAssets) :=
  Nat.div_mul_le_self _ _

theorem redeemAssets_exact_sandwich (cfg : PoolConfig) (sh S A : Nat)
    (hS : 0 < S + cfg.vShares) :
    redeemAssets cfg sh S A * (S + cfg.vShares) ≤ sh * (A + cfg.vAssets) ∧
    sh * (A + cfg.vAssets) < (redeemAssets cfg sh S A + 1) * (S + cfg.vShares) :=
  floorMulDiv_exact_sandwich sh (A + cfg.vAssets) (S + cfg.vShares) hS

theorem burnSharesForAssets_mul_ge (cfg : PoolConfig) (a S A : Nat)
    (hA : 0 < A + cfg.vAssets) :
    a * (S + cfg.vShares) ≤ burnSharesForAssets cfg a S A * (A + cfg.vAssets) :=
  ceilMulDiv_mul_ge a (S + cfg.vShares) (A + cfg.vAssets) hA

theorem burnSharesForAssets_exact_sandwich (cfg : PoolConfig) (a S A : Nat)
    (hA : 0 < A + cfg.vAssets) :
    a * (S + cfg.vShares) ≤ burnSharesForAssets cfg a S A * (A + cfg.vAssets) ∧
    burnSharesForAssets cfg a S A * (A + cfg.vAssets) <
      a * (S + cfg.vShares) + (A + cfg.vAssets) :=
  ceilMulDiv_exact_sandwich a (S + cfg.vShares) (A + cfg.vAssets) hA

theorem assetsForMintCeil_exact_sandwich (cfg : PoolConfig) (sh S A : Nat)
    (hS : 0 < S + cfg.vShares) :
    sh * (A + cfg.vAssets) ≤ assetsForMintCeil cfg sh S A * (S + cfg.vShares) ∧
    assetsForMintCeil cfg sh S A * (S + cfg.vShares) <
      sh * (A + cfg.vAssets) + (S + cfg.vShares) :=
  ceilMulDiv_exact_sandwich sh (A + cfg.vAssets) (S + cfg.vShares) hS

/-- Exact Galois connection between ceil-burn for `a` assets and floor-redeem of `sh` shares:
    burning at most `sh` shares suffices to withdraw `a` assets iff `sh` redeems at least `a`. -/
theorem burnSharesForAssets_le_iff_le_redeemAssets (cfg : PoolConfig) (a sh S A : Nat)
    (hA : 0 < A + cfg.vAssets) (hS : 0 < S + cfg.vShares) :
    burnSharesForAssets cfg a S A ≤ sh ↔ a ≤ redeemAssets cfg sh S A := by
  rw [burnSharesForAssets_eq_ceilMulDiv]
  unfold ceilMulDiv redeemAssets
  rw [ceilDiv_le_iff _ _ _ hA, Nat.le_div_iff_mul_le hS]

/-- Redeeming `sh ≤ S` yields at most real `A` whenever backing satisfies `S * vA ≤ A * vS`
    (equivalently, `(A + vA)/(S + vS) ≥ vA/vS`; always true when `vA = 0` or from genesis). -/
theorem redeemAssets_le_assets (cfg : PoolConfig) (sh S A : Nat)
    (hSh : sh ≤ S) (hBack : S * cfg.vAssets ≤ A * cfg.vShares) :
    redeemAssets cfg sh S A ≤ A := by
  unfold redeemAssets
  apply Nat.div_le_of_le_mul
  have h1 : sh * (A + cfg.vAssets) ≤ S * (A + cfg.vAssets) :=
    Nat.mul_le_mul_right _ hSh
  have h2 : S * (A + cfg.vAssets) ≤ (S + cfg.vShares) * A := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm S A]
    exact Nat.add_le_add_left (by rw [Nat.mul_comm cfg.vShares A]; exact hBack) _
  exact Nat.le_trans h1 h2

/-- Redeeming `sh ≤ S + vS` never exceeds effective assets `A + vA`. -/
theorem redeemAssets_le_effAssets (cfg : PoolConfig) (sh S A : Nat)
    (hSh : sh ≤ S + cfg.vShares) (hS : 0 < S + cfg.vShares) :
    redeemAssets cfg sh S A ≤ A + cfg.vAssets :=
  SharePool.redemptionOf_le_nav sh (S + cfg.vShares) (A + cfg.vAssets) hS hSh

/-- **Zero-Extraction Deposit-Then-Redeem Roundtrip (`roundtrip_deposit_withdraw_le`)**:
    Depositing `a` into `(S, A)` and immediately redeeming the minted shares yields `≤ a`.
    Holds unconditionally for every `PoolConfig`, `a`, `S`, and `A`. -/
theorem roundtrip_deposit_withdraw_le (cfg : PoolConfig) (a S A : Nat) :
    redeemAssets cfg (mintShares cfg a S A) (S + mintShares cfg a S A) (A + a) ≤ a := by
  unfold redeemAssets
  let m := mintShares cfg a S A
  have hm : m * (A + cfg.vAssets) ≤ a * (S + cfg.vShares) := mintShares_mul_le cfg a S A
  cases hD : S + m + cfg.vShares with
  | zero => simp
  | succ _ =>
    apply Nat.div_le_of_le_mul
    have hNum : m * (A + a + cfg.vAssets) ≤ (S + m + cfg.vShares) * a := by
      have hL : m * (A + a + cfg.vAssets) = m * (A + cfg.vAssets) + m * a := by
        rw [Nat.add_right_comm, Nat.mul_add]
      have hR : (S + m + cfg.vShares) * a = a * (S + cfg.vShares) + m * a := by
        rw [Nat.add_right_comm S m cfg.vShares, Nat.add_mul, Nat.mul_comm (S + cfg.vShares) a]
      omega
    simpa only [hD] using hNum

/-- **Roundtrip Mint-Then-Burn (`roundtrip_mint_burn_ge`)**:
    Depositing `a` mints at most as many shares as immediately burning to withdraw `a`. -/
theorem roundtrip_mint_burn_ge (cfg : PoolConfig) (a S A : Nat) :
    mintShares cfg a S A ≤
      burnSharesForAssets cfg a (S + mintShares cfg a S A) (A + a) := by
  by_cases hA : A + a + cfg.vAssets = 0
  · have ha : a = 0 := by omega
    subst ha
    simp
  · have hL : mintShares cfg a S A * (A + a + cfg.vAssets) =
        mintShares cfg a S A * (A + cfg.vAssets) + mintShares cfg a S A * a := by
      rw [Nat.add_right_comm, Nat.mul_add]
    have hR : a * (S + mintShares cfg a S A + cfg.vShares) =
        a * (S + cfg.vShares) + mintShares cfg a S A * a := by
      rw [Nat.add_right_comm S _ cfg.vShares, Nat.mul_add, Nat.mul_comm a (mintShares cfg a S A)]
    have hMul : mintShares cfg a S A * (A + a + cfg.vAssets) ≤
        a * (S + mintShares cfg a S A + cfg.vShares) := by
      have hm' := mintShares_mul_le cfg a S A
      omega
    have hFl : mintShares cfg a S A ≤ mintShares cfg a (S + mintShares cfg a S A) (A + a) := by
      unfold mintShares
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hA)).mpr hMul
    exact Nat.le_trans hFl
      (mintShares_le_burnSharesForAssets cfg a (S + mintShares cfg a S A) (A + a))

/-- **Roundtrip Withdraw-Then-Redeposit (`roundtrip_withdraw_deposit_le`)**:
    Withdrawing `a ≤ A` by burning `b = burnSharesForAssets cfg a S A ≤ S` shares and
    immediately re-depositing `a` yields at most `b` shares. -/
theorem roundtrip_withdraw_deposit_le (cfg : PoolConfig) (a S A : Nat)
    (hA : 0 < A + cfg.vAssets) (hAa : a ≤ A)
    (hB : burnSharesForAssets cfg a S A ≤ S) :
    mintShares cfg a (S - burnSharesForAssets cfg a S A) (A - a) ≤
      burnSharesForAssets cfg a S A := by
  have hbMul : a * (S + cfg.vShares) ≤ burnSharesForAssets cfg a S A * (A + cfg.vAssets) :=
    burnSharesForAssets_mul_ge cfg a S A hA
  by_cases hA' : A - a + cfg.vAssets = 0
  · simp [mintShares, hA']
  · unfold mintShares
    apply Nat.div_le_of_le_mul
    have h1 : a * (S - burnSharesForAssets cfg a S A + cfg.vShares) +
          a * burnSharesForAssets cfg a S A = a * (S + cfg.vShares) := by
      rw [← Nat.mul_add, Nat.add_right_comm (S - _) cfg.vShares _, Nat.sub_add_cancel hB]
    have h2 : burnSharesForAssets cfg a S A * (A - a + cfg.vAssets) +
          a * burnSharesForAssets cfg a S A = burnSharesForAssets cfg a S A * (A + cfg.vAssets) := by
      rw [Nat.mul_comm a _, ← Nat.mul_add, Nat.add_right_comm (A - a) cfg.vAssets a,
        Nat.sub_add_cancel hAa]
    rw [Nat.mul_comm (A - a + cfg.vAssets) _]
    omega

/-- **Deposit Ratio Non-Dilution (`deposit_preserves_ratio_ge`)**:
    Depositing `a` and minting `mintShares cfg a S A` never decreases backing per virtual share. -/
theorem deposit_preserves_ratio_ge (cfg : PoolConfig) (a S A : Nat) :
    (A + cfg.vAssets) * (S + mintShares cfg a S A + cfg.vShares) ≤
      (A + a + cfg.vAssets) * (S + cfg.vShares) := by
  have hm : mintShares cfg a S A * (A + cfg.vAssets) ≤ a * (S + cfg.vShares) :=
    mintShares_mul_le cfg a S A
  have h1 : (A + cfg.vAssets) * (S + mintShares cfg a S A + cfg.vShares) =
      (A + cfg.vAssets) * (S + cfg.vShares) + mintShares cfg a S A * (A + cfg.vAssets) := by
    rw [Nat.add_right_comm S _ cfg.vShares, Nat.mul_add,
      Nat.mul_comm (A + cfg.vAssets) (mintShares cfg a S A)]
  have h2 : (A + a + cfg.vAssets) * (S + cfg.vShares) =
      (A + cfg.vAssets) * (S + cfg.vShares) + a * (S + cfg.vShares) := by
    rw [Nat.add_right_comm A a cfg.vAssets, Nat.add_mul]
  omega

/-- **Capped Withdrawal Ratio Non-Dilution (`withdraw_capped_preserves_ratio_ge`)**:
    Burning `sh ≤ S` shares for `payout ≤ redeemAssets cfg sh S A` never decreases backing
    per virtual share. -/
theorem withdraw_capped_preserves_ratio_ge (cfg : PoolConfig) (sh S A payout : Nat)
    (hSh : sh ≤ S) (hS : 0 < S + cfg.vShares)
    (hPay : payout ≤ redeemAssets cfg sh S A) :
    (A + cfg.vAssets) * (S - sh + cfg.vShares) ≤
      (A - payout + cfg.vAssets) * (S + cfg.vShares) := by
  have hRedLe : redeemAssets cfg sh S A ≤ A + cfg.vAssets :=
    redeemAssets_le_effAssets cfg sh S A (Nat.le_trans hSh (Nat.le_add_right S cfg.vShares)) hS
  have hPayLe : payout ≤ A + cfg.vAssets := Nat.le_trans hPay hRedLe
  have hMul : payout * (S + cfg.vShares) ≤ sh * (A + cfg.vAssets) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hPay) (redeemAssets_mul_le cfg sh S A)
  have hShLe : sh ≤ S + cfg.vShares := Nat.le_trans hSh (Nat.le_add_right _ _)
  have h1 : (A + cfg.vAssets) * (S - sh + cfg.vShares) + sh * (A + cfg.vAssets) =
      (A + cfg.vAssets) * (S + cfg.vShares) := by
    rw [Nat.mul_comm sh (A + cfg.vAssets), ← Nat.mul_add,
      Nat.add_right_comm (S - sh) cfg.vShares sh, Nat.sub_add_cancel hSh]
  have h2 : (A + cfg.vAssets - payout) * (S + cfg.vShares) + payout * (S + cfg.vShares) =
      (A + cfg.vAssets) * (S + cfg.vShares) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hPayLe]
  have hSubLe : A + cfg.vAssets - payout ≤ A - payout + cfg.vAssets := by omega
  have hMono : (A + cfg.vAssets - payout) * (S + cfg.vShares) ≤
      (A - payout + cfg.vAssets) * (S + cfg.vShares) :=
    Nat.mul_le_mul_right _ hSubLe
  omega

/-- **Floor-Redemption Withdrawal Ratio Non-Dilution (`withdraw_preserves_ratio_ge`)**:
    Burning `sh ≤ S` shares and paying `redeemAssets cfg sh S A` never decreases backing per
    virtual share. -/
theorem withdraw_preserves_ratio_ge (cfg : PoolConfig) (sh S A : Nat)
    (hSh : sh ≤ S) (hS : 0 < S + cfg.vShares) :
    (A + cfg.vAssets) * (S - sh + cfg.vShares) ≤
      (A - redeemAssets cfg sh S A + cfg.vAssets) * (S + cfg.vShares) :=
  withdraw_capped_preserves_ratio_ge cfg sh S A _ hSh hS (Nat.le_refl _)

/-- **Ceil-Burn Withdrawal Ratio Non-Dilution (`ceil_burn_preserves_ratio_ge`)**:
    Burning `b = burnSharesForAssets cfg a S A ≤ S` shares for `a ≤ A` assets never
    decreases backing per virtual share. -/
theorem ceil_burn_preserves_ratio_ge (cfg : PoolConfig) (a S A : Nat)
    (hA : 0 < A + cfg.vAssets) (hAa : a ≤ A)
    (hB : burnSharesForAssets cfg a S A ≤ S) :
    (A + cfg.vAssets) * (S - burnSharesForAssets cfg a S A + cfg.vShares) ≤
      (A - a + cfg.vAssets) * (S + cfg.vShares) := by
  have hbGe : a * (S + cfg.vShares) ≤ burnSharesForAssets cfg a S A * (A + cfg.vAssets) :=
    burnSharesForAssets_mul_ge cfg a S A hA
  have h1 : (A + cfg.vAssets) * (S - burnSharesForAssets cfg a S A + cfg.vShares) +
        burnSharesForAssets cfg a S A * (A + cfg.vAssets) =
      (A + cfg.vAssets) * (S + cfg.vShares) := by
    rw [Nat.mul_comm (burnSharesForAssets cfg a S A) (A + cfg.vAssets), ← Nat.mul_add,
      Nat.add_right_comm (S - _) cfg.vShares _, Nat.sub_add_cancel hB]
  have h2 : (A - a + cfg.vAssets) * (S + cfg.vShares) + a * (S + cfg.vShares) =
      (A + cfg.vAssets) * (S + cfg.vShares) := by
    rw [← Nat.add_mul, Nat.add_right_comm (A - a) cfg.vAssets a, Nat.sub_add_cancel hAa]
  omega

/-- **Ceil-Mint Ratio Non-Dilution (`ceil_mint_preserves_ratio_ge`)**:
    Collecting `assetsForMintCeil cfg sh S A` assets to mint `sh` shares never decreases
    backing per virtual share. -/
theorem ceil_mint_preserves_ratio_ge (cfg : PoolConfig) (sh S A : Nat)
    (hS : 0 < S + cfg.vShares) :
    (A + cfg.vAssets) * (S + sh + cfg.vShares) ≤
      (A + assetsForMintCeil cfg sh S A + cfg.vAssets) * (S + cfg.vShares) := by
  have hGe := (assetsForMintCeil_exact_sandwich cfg sh S A hS).1
  have h1 : (A + cfg.vAssets) * (S + sh + cfg.vShares) =
      (A + cfg.vAssets) * (S + cfg.vShares) + sh * (A + cfg.vAssets) := by
    rw [Nat.add_right_comm S sh cfg.vShares, Nat.mul_add,
      Nat.mul_comm (A + cfg.vAssets) sh]
  have h2 : (A + assetsForMintCeil cfg sh S A + cfg.vAssets) * (S + cfg.vShares) =
      (A + cfg.vAssets) * (S + cfg.vShares) + assetsForMintCeil cfg sh S A * (S + cfg.vShares) := by
    rw [Nat.add_right_comm A _ cfg.vAssets, Nat.add_mul]
  omega

/-- Generic entry-then-exit rounding loss bound at ANY state `(S, A)` with `0 < S + vS`,
    `0 < A + vA`: depositing `a` and immediately redeeming `m = mintShares cfg a S A` recovers
    `out` within `(a - out) * (S + m + vS) ≤ (S + m + vS - 1) + (A + vA - 1)`. -/
theorem roundtrip_loss_bound (cfg : PoolConfig) (a S A : Nat)
    (hS : 0 < S + cfg.vShares) (hA : 0 < A + cfg.vAssets) :
    let m := mintShares cfg a S A
    let out := redeemAssets cfg m (S + m) (A + a)
    out ≤ a ∧
    (a - out) * (S + m + cfg.vShares) ≤ (S + m + cfg.vShares - 1) + (A + cfg.vAssets - 1) := by
  intro m out
  refine ⟨roundtrip_deposit_withdraw_le cfg a S A, ?_⟩
  have hmSand := (mintShares_exact_sandwich cfg a S A hA).2
  have hOutSand := (redeemAssets_exact_sandwich cfg m (S + m) (A + a) (by omega)).2
  have hM1 : a * (S + cfg.vShares) ≤ m * (A + cfg.vAssets) + (A + cfg.vAssets - 1) := by
    dsimp only [m] at hmSand ⊢
    rw [Nat.add_mul, Nat.one_mul] at hmSand
    omega
  have hM2 : m * (A + a + cfg.vAssets) ≤
      out * (S + m + cfg.vShares) + (S + m + cfg.vShares - 1) := by
    dsimp only [out] at hOutSand ⊢
    rw [Nat.add_mul, Nat.one_mul] at hOutSand
    omega
  have hA1 : a * (S + m + cfg.vShares) = a * (S + cfg.vShares) + m * a := by
    rw [Nat.add_right_comm S m cfg.vShares, Nat.mul_add, Nat.mul_comm a m]
  have hA2 : m * (A + a + cfg.vAssets) = m * (A + cfg.vAssets) + m * a := by
    rw [Nat.add_right_comm A a cfg.vAssets, Nat.mul_add]
  have hSub : (a - out) * (S + m + cfg.vShares) + out * (S + m + cfg.vShares) =
      a * (S + m + cfg.vShares) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (roundtrip_deposit_withdraw_le cfg a S A)]
  omega

/-- **First-Deposit Donation Lock & Virtual-Offset Bound (`first_deposit_donation_bound`)**:
    When a pool starts empty (`S = 0`) with an unsolicited pre-existing donation `don`,
    depositing `a` (`m := mintShares cfg a 0 don`) yields `out := redeemAssets cfg m m (don + a)`:
    1. Zero stolen donation: `out ≤ a`;
    2. Virtual-offset loss bound:
       `(a - out) * (m + cfg.vShares) ≤ (m + cfg.vShares - 1) + (don + cfg.vAssets - 1)`;
    3. Dust-rejection threshold: `don + cfg.vAssets ≤ a * cfg.vShares → 1 ≤ m`. -/
theorem first_deposit_donation_bound (cfg : PoolConfig) (don a : Nat)
    (hVs : 0 < cfg.vShares) (hVa : 0 < cfg.vAssets) :
    let m := mintShares cfg a 0 don
    let out := redeemAssets cfg m m (don + a)
    out ≤ a ∧
    (a - out) * (m + cfg.vShares) ≤ (m + cfg.vShares - 1) + (don + cfg.vAssets - 1) ∧
    (don + cfg.vAssets ≤ a * cfg.vShares → 1 ≤ m) := by
  have h := roundtrip_loss_bound cfg a 0 don (by simpa using hVs) (by omega)
  dsimp only at h ⊢
  simp only [Nat.zero_add] at h ⊢
  refine ⟨h.1, h.2, fun hTh => ?_⟩
  unfold mintShares
  rw [Nat.zero_add]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- **Virtual-Offset Share-Inflation Defense (`virtual_offset_inflation_no_profit`)**:
    For an attacker holding `attSh` shares after seeding `seed` and donating `don`, followed by
    a victim depositing `victim` (`vicSh := mintShares cfg victim attSh (seed + don)`):
    1. Attacker's redemption `attOut` satisfies `attOut ≤ seed + don + cfg.vAssets - 1`
       (and when `cfg.vAssets = 1`, `attOut ≤ seed + don` — ZERO attacker profit!);
    2. Victim's loss against immediate exit is bounded by
       `(victim - vicOut) * (attSh + cfg.vShares + vicSh) ≤
        (attSh + cfg.vShares + vicSh - 1) + (seed + don + cfg.vAssets - 1)`. -/
theorem virtual_offset_inflation_no_profit (cfg : PoolConfig) (seed don victim attSh : Nat)
    (hVs : 0 < cfg.vShares) (hVa : 0 < cfg.vAssets) :
    let A₁ := seed + don
    let vicSh := mintShares cfg victim attSh A₁
    let attOut := redeemAssets cfg attSh (attSh + vicSh) (A₁ + victim)
    let vicOut := redeemAssets cfg vicSh (attSh + vicSh) (A₁ + victim)
    attOut ≤ A₁ + cfg.vAssets - 1 ∧
    (cfg.vAssets = 1 → attOut ≤ A₁) ∧
    vicOut ≤ victim ∧
    (victim - vicOut) * (attSh + cfg.vShares + vicSh) ≤
      (attSh + cfg.vShares + vicSh - 1) + (A₁ + cfg.vAssets - 1) := by
  intro A₁ vicSh attOut vicOut
  have hA1 : 0 < A₁ + cfg.vAssets := by omega
  have hS2 : 0 < attSh + vicSh + cfg.vShares := by omega
  have hAttLt : attOut < A₁ + cfg.vAssets := by
    unfold attOut redeemAssets
    apply (Nat.div_lt_iff_lt_mul hS2).mpr
    have hVic := (mintShares_exact_sandwich cfg victim attSh A₁ hA1).2
    have hAV : attSh * victim ≤ victim * (attSh + cfg.vShares) := by
      rw [Nat.mul_comm attSh victim]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have h1 : attSh * (A₁ + victim + cfg.vAssets) =
        attSh * (A₁ + cfg.vAssets) + attSh * victim := by
      rw [Nat.add_right_comm A₁ victim cfg.vAssets, Nat.mul_add]
    have h2 : (A₁ + cfg.vAssets) * (attSh + vicSh + cfg.vShares) =
        attSh * (A₁ + cfg.vAssets) + (vicSh + cfg.vShares) * (A₁ + cfg.vAssets) := by
      rw [Nat.add_assoc attSh vicSh cfg.vShares, Nat.mul_add,
        Nat.mul_comm (A₁ + cfg.vAssets) attSh, Nat.mul_comm (A₁ + cfg.vAssets) (vicSh + cfg.vShares)]
    have h3 : (vicSh + 1) * (A₁ + cfg.vAssets) ≤ (vicSh + cfg.vShares) * (A₁ + cfg.vAssets) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : attSh * (A₁ + cfg.vAssets) + attSh * victim <
        attSh * (A₁ + cfg.vAssets) + (vicSh + 1) * (A₁ + cfg.vAssets) :=
      Nat.add_lt_add_left (Nat.lt_of_le_of_lt hAV hVic) _
    exact Nat.lt_of_lt_of_le (by rw [h1]; exact h4) (by rw [h2]; exact Nat.add_le_add_left h3 _)
  have hVic := roundtrip_loss_bound cfg victim attSh A₁ (by omega) hA1
  dsimp only at hVic
  have hVicOut : vicOut = redeemAssets cfg vicSh (attSh + vicSh) (A₁ + victim) := rfl
  have hComm : attSh + vicSh + cfg.vShares = attSh + cfg.vShares + vicSh := by omega
  refine ⟨by omega, fun hv => by omega, hVicOut ▸ hVic.1, ?_⟩
  rw [← hComm]
  exact hVic.2

/-- **First-Deposit Dead-Shares Lock (`first_deposit_dead_shares_lock`)**:
    Locking `deadSh` dead shares on first deposit (`deadSh < a`, `newTot = don + a`,
    `mint = a - deadSh`) binds `redemptionOf mint newTot (don + a) = mint ≤ a` and
    preserves `mint + deadSh ≤ newTot`. -/
theorem first_deposit_dead_shares_lock (don a deadSh : Nat) (hAmt : deadSh < a) :
    let newTot := don + a
    let mint := a - deadSh
    SharePool.redemptionOf mint newTot (don + a) = mint ∧
    mint + deadSh ≤ newTot ∧
    SharePool.redemptionOf mint newTot (don + a) ≤ a := by
  have h := SharePool.first_deposit_locks_donation_redemption don a deadSh hAmt
  exact ⟨h.2.1, by omega, h.2.2⟩

/-- **General Dead-Shares Anti-Inflation Bound (`dead_shares_inflation_bound`)**:
    For any permanent dead-share floor `D ≥ 1`, attacker shares `s`, initial assets `cap`,
    attacker donation `C`, and victim deposit `A`, whenever `s * cap ≤ C * (D * D + (D - 1) * s)`,
    the attacker's post-victim exit is bounded by `redemptionOf s (D + s) cap + C`. -/
theorem dead_shares_inflation_bound (D s cap C A : Nat)
    (hD : 1 ≤ D) (hN1 : 0 < cap + C)
    (hCond : s * cap ≤ C * (D * D + (D - 1) * s)) :
    let T0 := D + s
    let N1 := cap + C
    let m := SharePool.sharesOf A T0 N1
    SharePool.redemptionOf s (T0 + m) (N1 + A) ≤ SharePool.redemptionOf s T0 cap + C := by
  intro T0 N1 m
  have hT0Pos : 0 < T0 := by omega
  have hT2Pos : 0 < T0 + m := by omega
  let q0 := SharePool.redemptionOf s T0 cap
  have hAT0 : A * T0 + 1 ≤ (m + 1) * N1 := by
    have hS := (floorMulDiv_exact_sandwich A T0 N1 hN1).2
    change A * T0 < (m + 1) * N1 at hS
    omega
  have hq0 : s * cap + 1 ≤ (q0 + 1) * T0 := by
    have hS := (floorMulDiv_exact_sandwich s cap T0 hT0Pos).2
    change s * cap < (q0 + 1) * T0 at hS
    omega
  have hKey : s * cap + s * C ≤ C * D * (T0 + m) := by
    have hsub : D * D + (D - 1) * s + s = D * (D + s) := by
      rw [Nat.mul_add, Nat.sub_mul, Nat.one_mul]
      have hds : s ≤ D * s := by
        calc s = 1 * s := (Nat.one_mul s).symm
          _ ≤ D * s := Nat.mul_le_mul_right s hD
      omega
    have h1 : C * (D * D + (D - 1) * s) + s * C = C * D * T0 := by
      calc C * (D * D + (D - 1) * s) + s * C
          = C * (D * D + (D - 1) * s) + C * s := by rw [Nat.mul_comm s C]
        _ = C * (D * D + (D - 1) * s + s) := (Nat.mul_add C _ s).symm
        _ = C * (D * T0) := by rw [hsub]
        _ = C * D * T0 := by ac_rfl
    have h2 : C * D * T0 ≤ C * D * (T0 + m) :=
      Nat.mul_le_mul_left (C * D) (Nat.le_add_right T0 m)
    omega
  have hLhs : s * (N1 + A) * T0 + s ≤ s * N1 * (T0 + m) + s * N1 := by
    have hMul := Nat.mul_le_mul_left s hAT0
    have hA1 : s * (N1 + A) * T0 + s = s * N1 * T0 + s * (A * T0 + 1) := by
      rw [Nat.mul_add s N1 A, Nat.add_mul, Nat.mul_add s (A * T0) 1, Nat.mul_one,
        Nat.mul_assoc s A T0]
      omega
    have hA2 : s * N1 * T0 + s * ((m + 1) * N1) = s * N1 * (T0 + m) + s * N1 := by
      rw [Nat.mul_add (s * N1) T0 m, Nat.add_mul m 1 N1, Nat.one_mul, Nat.mul_add s (m * N1) N1]
      have hcm : s * (m * N1) = s * N1 * m := by ac_rfl
      rw [hcm]; omega
    rw [hA1, ← hA2]
    exact Nat.add_le_add_left hMul _
  have hRhs : (s * cap + 1 + C * T0) * (T0 + m) ≤ (q0 + C + 1) * (T0 + m) * T0 := by
    have h1 : s * cap + 1 + C * T0 ≤ (q0 + C + 1) * T0 := by
      have hExp : (q0 + C + 1) * T0 = (q0 + 1) * T0 + C * T0 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      omega
    have h2 := Nat.mul_le_mul_right (T0 + m) h1
    have h3 : (q0 + C + 1) * T0 * (T0 + m) = (q0 + C + 1) * (T0 + m) * T0 := by ac_rfl
    omega
  have hGap : s * N1 * (T0 + m) + s * N1 < (s * cap + 1 + C * T0) * (T0 + m) + s := by
    have hSN1 : s * N1 = s * cap + s * C := Nat.mul_add s cap C
    have hCT0 : C * T0 = C * D + s * C := by rw [Nat.mul_add C D s, Nat.mul_comm C s]
    have hExp1 : (s * cap + 1 + C * T0) * (T0 + m) =
        s * N1 * (T0 + m) + C * D * (T0 + m) + (T0 + m) := by
      rw [hSN1, hCT0, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    rw [hExp1, hSN1]
    omega
  have hStrict : s * (N1 + A) < (q0 + C + 1) * (T0 + m) :=
    Nat.lt_of_mul_lt_mul_right (show s * (N1 + A) * T0 < (q0 + C + 1) * (T0 + m) * T0 by omega)
  unfold SharePool.redemptionOf
  exact Nat.le_pred_of_lt ((Nat.div_lt_iff_lt_mul hT2Pos).mpr hStrict)

/-! ### 2. `UInt64` Checked Share-Pool Math (`u64_no_overflow_iff`) -/

/-- Checked `UInt64` virtual-offset share minting (`mulDivFloor64` matching `TypedMath`). -/
@[inline] def mintShares64 (vShares vAssets assets totalShares totalAssets : UInt64) :
    SolanaM UInt64 := do
  let effS ← checkedAdd64Err totalShares vShares
  let effA ← checkedAdd64Err totalAssets vAssets
  mulDivFloor64 assets effS effA

/-- Checked `UInt64` virtual-offset asset redemption (`mulDivFloor64` matching `TypedMath`). -/
@[inline] def redeemAssets64 (vShares vAssets shares totalShares totalAssets : UInt64) :
    SolanaM UInt64 := do
  let effS ← checkedAdd64Err totalShares vShares
  let effA ← checkedAdd64Err totalAssets vAssets
  mulDivFloor64 shares effA effS

/-- Checked `UInt64` virtual-offset ceil-burn calculation (`mulDivCeil64` matching `TypedMath`). -/
@[inline] def burnSharesForAssets64 (vShares vAssets assets totalShares totalAssets : UInt64) :
    SolanaM UInt64 := do
  let effS ← checkedAdd64Err totalShares vShares
  let effA ← checkedAdd64Err totalAssets vAssets
  mulDivCeil64 assets effS effA

theorem mintShares64_metaPres (vS vA a S A : UInt64) :
    SvmMetaPres (mintShares64 vS vA a S A) :=
  SvmMetaPres.bind (checkedAdd64Err_metaPres S vS) fun _ =>
    SvmMetaPres.bind (checkedAdd64Err_metaPres A vA) fun _ => mulDivFloor64_metaPres _ _ _

theorem redeemAssets64_metaPres (vS vA sh S A : UInt64) :
    SvmMetaPres (redeemAssets64 vS vA sh S A) :=
  SvmMetaPres.bind (checkedAdd64Err_metaPres S vS) fun _ =>
    SvmMetaPres.bind (checkedAdd64Err_metaPres A vA) fun _ => mulDivFloor64_metaPres _ _ _

theorem burnSharesForAssets64_metaPres (vS vA a S A : UInt64) :
    SvmMetaPres (burnSharesForAssets64 vS vA a S A) :=
  SvmMetaPres.bind (checkedAdd64Err_metaPres S vS) fun _ =>
    SvmMetaPres.bind (checkedAdd64Err_metaPres A vA) fun _ => mulDivCeil64_metaPres _ _ _

theorem mintShares64_cpiPres (vS vA a S A : UInt64) :
    SvmCpiPres (mintShares64 vS vA a S A) :=
  (mintShares64_metaPres vS vA a S A).to_cpiPres

theorem redeemAssets64_cpiPres (vS vA sh S A : UInt64) :
    SvmCpiPres (redeemAssets64 vS vA sh S A) :=
  (redeemAssets64_metaPres vS vA sh S A).to_cpiPres

theorem burnSharesForAssets64_cpiPres (vS vA a S A : UInt64) :
    SvmCpiPres (burnSharesForAssets64 vS vA a S A) :=
  (burnSharesForAssets64_metaPres vS vA a S A).to_cpiPres

private theorem checkedAdd64Err_mem_eq {a b r : UInt64} {s s' : SvmState}
    (h : checkedAdd64Err a b Err.arithmeticOverflow s = .ok r s') : s' = s :=
  (checkedAdd64Err_ok_iff a b Err.arithmeticOverflow r s s').mp h |>.2.2.2

theorem mintShares64_memStackOr (vS vA a S A q : UInt64) (W : Ptr → Prop)
    {s s' : SvmState} (hSp : StackRoom s 8)
    (h : mintShares64 vS vA a S A s = .ok q s') : MemStackOr s s' W := by
  unfold mintShares64 at h
  rcases (bind_ok_iff ..).mp h with ⟨effS, s1, h1, hRest⟩
  obtain rfl := checkedAdd64Err_mem_eq h1
  rcases (bind_ok_iff ..).mp hRest with ⟨effA, s2, h2, h3⟩
  obtain rfl := checkedAdd64Err_mem_eq h2
  exact mulDivFloor64_memStackOr a effS effA q W hSp h3

theorem redeemAssets64_memStackOr (vS vA sh S A q : UInt64) (W : Ptr → Prop)
    {s s' : SvmState} (hSp : StackRoom s 8)
    (h : redeemAssets64 vS vA sh S A s = .ok q s') : MemStackOr s s' W := by
  unfold redeemAssets64 at h
  rcases (bind_ok_iff ..).mp h with ⟨effS, s1, h1, hRest⟩
  obtain rfl := checkedAdd64Err_mem_eq h1
  rcases (bind_ok_iff ..).mp hRest with ⟨effA, s2, h2, h3⟩
  obtain rfl := checkedAdd64Err_mem_eq h2
  exact mulDivFloor64_memStackOr sh effA effS q W hSp h3

theorem burnSharesForAssets64_memStackOr (vS vA a S A q : UInt64) (W : Ptr → Prop)
    {s s' : SvmState} (hSp : StackRoom s 8)
    (h : burnSharesForAssets64 vS vA a S A s = .ok q s') : MemStackOr s s' W := by
  unfold burnSharesForAssets64 at h
  rcases (bind_ok_iff ..).mp h with ⟨effS, s1, h1, hRest⟩
  obtain rfl := checkedAdd64Err_mem_eq h1
  rcases (bind_ok_iff ..).mp hRest with ⟨effA, s2, h2, h3⟩
  obtain rfl := checkedAdd64Err_mem_eq h2
  exact mulDivCeil64_memStackOr a effS effA q W hSp h3

/-- Direct `UInt64` no-overflow equivalence for `TypedMath.mulDivFloor64`. -/
theorem mulDivFloor64_u64_no_overflow_iff (a b d q : UInt64) (s : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) :
    (∃ s', mulDivFloor64 a b d s = .ok q s') ↔
      0 < d.toNat ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧
      q.toNat = a.toNat * b.toNat / d.toNat := by
  rw [mulDivFloor64_exists_ok_iff a b d q s hSp]
  exact ⟨fun ⟨hd, hLt, hq⟩ => ⟨Nat.pos_of_ne_zero fun hz => hd (UInt64.toNat_inj.mp hz), hLt, hq⟩,
         fun ⟨hd, hLt, hq⟩ => ⟨fun hz => by subst hz; exact Nat.lt_irrefl 0 hd, hLt, hq⟩⟩

/-- Direct `UInt64` no-overflow equivalence for `TypedMath.mulDivCeil64`. -/
theorem mulDivCeil64_u64_no_overflow_iff (a b d q : UInt64) (s : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) :
    (∃ s', mulDivCeil64 a b d s = .ok q s') ↔
      0 < d.toNat ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  rw [mulDivCeil64_exists_ok_iff a b d q s hSp]
  exact ⟨fun ⟨hd, hLt, hq⟩ => ⟨Nat.pos_of_ne_zero fun hz => hd (UInt64.toNat_inj.mp hz), hLt, hq⟩,
         fun ⟨hd, hLt, hq⟩ => ⟨fun hz => by subst hz; exact Nat.lt_irrefl 0 hd, hLt, hq⟩⟩

/-- Exact overflow-free characterization for `mintShares64`. -/
theorem mintShares64_no_overflow_iff (vS vA a S A q : UInt64) (s : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) :
    (∃ s', mintShares64 vS vA a S A s = .ok q s') ↔
      S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧
      0 < A.toNat + vA.toNat ∧
      mintShares ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat < 2 ^ 64 ∧
      q.toNat = mintShares ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat := by
  unfold mintShares64 mintShares
  constructor
  · rintro ⟨s', h⟩
    rcases (bind_ok_iff ..).mp h with ⟨effS, s1, h1, hRest⟩
    have ⟨hS, heS, hES, rfl⟩ := (checkedAdd64Err_ok_iff S vS Err.arithmeticOverflow effS s s1).mp h1
    rcases (bind_ok_iff ..).mp hRest with ⟨effA, s2, h2, h3⟩
    have ⟨hA, heA, hEA, rfl⟩ := (checkedAdd64Err_ok_iff A vA Err.arithmeticOverflow effA s1 s2).mp h2
    subst heS heA
    have ⟨hd, hLt, hq⟩ := (mulDivFloor64_u64_no_overflow_iff a (S + vS) (A + vA) q s2 hSp).mp ⟨s', h3⟩
    rw [hEA] at hd
    rw [hES, hEA] at hLt hq
    exact ⟨hS, hA, hd, hLt, hq⟩
  · rintro ⟨hS, hA, hd, hLt, hq⟩
    have h1 := checkedAdd64Err_succeeds S vS Err.arithmeticOverflow s hS
    have h2 := checkedAdd64Err_succeeds A vA Err.arithmeticOverflow s hA
    have hES := u64_add_toNat_noWrap hS
    have hEA := u64_add_toNat_noWrap hA
    have ⟨s', h3⟩ := (mulDivFloor64_u64_no_overflow_iff a (S + vS) (A + vA) q s hSp).mpr
      ⟨by rwa [hEA], by rwa [hES, hEA], by rwa [hES, hEA]⟩
    exact ⟨s', (bind_ok_iff ..).mpr ⟨S + vS, s, h1, (bind_ok_iff ..).mpr ⟨A + vA, s, h2, h3⟩⟩⟩

/-- Exact overflow-free characterization for `redeemAssets64`. -/
theorem redeemAssets64_no_overflow_iff (vS vA sh S A q : UInt64) (s : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) :
    (∃ s', redeemAssets64 vS vA sh S A s = .ok q s') ↔
      S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧
      0 < S.toNat + vS.toNat ∧
      redeemAssets ⟨vS.toNat, vA.toNat⟩ sh.toNat S.toNat A.toNat < 2 ^ 64 ∧
      q.toNat = redeemAssets ⟨vS.toNat, vA.toNat⟩ sh.toNat S.toNat A.toNat := by
  unfold redeemAssets64 redeemAssets
  constructor
  · rintro ⟨s', h⟩
    rcases (bind_ok_iff ..).mp h with ⟨effS, s1, h1, hRest⟩
    have ⟨hS, heS, hES, rfl⟩ := (checkedAdd64Err_ok_iff S vS Err.arithmeticOverflow effS s s1).mp h1
    rcases (bind_ok_iff ..).mp hRest with ⟨effA, s2, h2, h3⟩
    have ⟨hA, heA, hEA, rfl⟩ := (checkedAdd64Err_ok_iff A vA Err.arithmeticOverflow effA s1 s2).mp h2
    subst heS heA
    have ⟨hd, hLt, hq⟩ := (mulDivFloor64_u64_no_overflow_iff sh (A + vA) (S + vS) q s2 hSp).mp ⟨s', h3⟩
    rw [hES] at hd
    rw [hES, hEA] at hLt hq
    exact ⟨hS, hA, hd, hLt, hq⟩
  · rintro ⟨hS, hA, hd, hLt, hq⟩
    have h1 := checkedAdd64Err_succeeds S vS Err.arithmeticOverflow s hS
    have h2 := checkedAdd64Err_succeeds A vA Err.arithmeticOverflow s hA
    have hES := u64_add_toNat_noWrap hS
    have hEA := u64_add_toNat_noWrap hA
    have ⟨s', h3⟩ := (mulDivFloor64_u64_no_overflow_iff sh (A + vA) (S + vS) q s hSp).mpr
      ⟨by rwa [hES], by rwa [hES, hEA], by rwa [hES, hEA]⟩
    exact ⟨s', (bind_ok_iff ..).mpr ⟨S + vS, s, h1, (bind_ok_iff ..).mpr ⟨A + vA, s, h2, h3⟩⟩⟩

/-- Exact overflow-free characterization for `burnSharesForAssets64`. -/
theorem burnSharesForAssets64_no_overflow_iff (vS vA a S A q : UInt64) (s : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) :
    (∃ s', burnSharesForAssets64 vS vA a S A s = .ok q s') ↔
      S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧
      0 < A.toNat + vA.toNat ∧
      burnSharesForAssets ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat < 2 ^ 64 ∧
      q.toNat = burnSharesForAssets ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat := by
  unfold burnSharesForAssets64 burnSharesForAssets
  constructor
  · rintro ⟨s', h⟩
    rcases (bind_ok_iff ..).mp h with ⟨effS, s1, h1, hRest⟩
    have ⟨hS, heS, hES, rfl⟩ := (checkedAdd64Err_ok_iff S vS Err.arithmeticOverflow effS s s1).mp h1
    rcases (bind_ok_iff ..).mp hRest with ⟨effA, s2, h2, h3⟩
    have ⟨hA, heA, hEA, rfl⟩ := (checkedAdd64Err_ok_iff A vA Err.arithmeticOverflow effA s1 s2).mp h2
    subst heS heA
    have ⟨hd, hLt, hq⟩ := (mulDivCeil64_u64_no_overflow_iff a (S + vS) (A + vA) q s2 hSp).mp ⟨s', h3⟩
    rw [hEA] at hd
    rw [hES, hEA] at hLt hq
    exact ⟨hS, hA, hd, hLt, hq⟩
  · rintro ⟨hS, hA, hd, hLt, hq⟩
    have h1 := checkedAdd64Err_succeeds S vS Err.arithmeticOverflow s hS
    have h2 := checkedAdd64Err_succeeds A vA Err.arithmeticOverflow s hA
    have hES := u64_add_toNat_noWrap hS
    have hEA := u64_add_toNat_noWrap hA
    have ⟨s', h3⟩ := (mulDivCeil64_u64_no_overflow_iff a (S + vS) (A + vA) q s hSp).mpr
      ⟨by rwa [hEA], by rwa [hES, hEA], by rwa [hES, hEA]⟩
    exact ⟨s', (bind_ok_iff ..).mpr ⟨S + vS, s, h1, (bind_ok_iff ..).mpr ⟨A + vA, s, h2, h3⟩⟩⟩

/-- **Unified `UInt64` Checked Math Bridge (`u64_no_overflow_iff`)**:
    Bridges `mintShares64`, `redeemAssets64`, and `burnSharesForAssets64`
    (`TypedMath.mulDivFloor64` / `mulDivCeil64`) directly to pure `Nat` `PoolConfig` math. -/
theorem u64_no_overflow_iff (vS vA a S A q : UInt64) (s : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) :
    let cfg : PoolConfig := ⟨vS.toNat, vA.toNat⟩
    ((∃ s', mintShares64 vS vA a S A s = .ok q s') ↔
      S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧
      0 < A.toNat + vA.toNat ∧
      mintShares cfg a.toNat S.toNat A.toNat < 2 ^ 64 ∧
      q.toNat = mintShares cfg a.toNat S.toNat A.toNat) ∧
    ((∃ s', redeemAssets64 vS vA a S A s = .ok q s') ↔
      S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧
      0 < S.toNat + vS.toNat ∧
      redeemAssets cfg a.toNat S.toNat A.toNat < 2 ^ 64 ∧
      q.toNat = redeemAssets cfg a.toNat S.toNat A.toNat) ∧
    ((∃ s', burnSharesForAssets64 vS vA a S A s = .ok q s') ↔
      S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧
      0 < A.toNat + vA.toNat ∧
      burnSharesForAssets cfg a.toNat S.toNat A.toNat < 2 ^ 64 ∧
      q.toNat = burnSharesForAssets cfg a.toNat S.toNat A.toNat) :=
  ⟨mintShares64_no_overflow_iff vS vA a S A q s hSp,
   redeemAssets64_no_overflow_iff vS vA a S A q s hSp,
   burnSharesForAssets64_no_overflow_iff vS vA a S A q s hSp⟩

theorem mintShares64_succeeds (vS vA a S A : UInt64) (s : SvmState)
    (hS : S.toNat + vS.toNat < 2 ^ 64) (hA : A.toNat + vA.toNat < 2 ^ 64)
    (hAPos : 0 < A.toNat + vA.toNat)
    (hNoOv : mintShares ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat < 2 ^ 64)
    (hSp : 8 ≤ s.stackSp.toNat) :
    ∃ q s', mintShares64 vS vA a S A s = .ok q s' ∧
      q.toNat = mintShares ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat := by
  let q := UInt64.ofNat (mintShares ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat)
  have hq : q.toNat = mintShares ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hNoOv
  have ⟨s', hOk⟩ := (mintShares64_no_overflow_iff vS vA a S A q s hSp).mpr
    ⟨hS, hA, hAPos, hNoOv, hq⟩
  exact ⟨q, s', hOk, hq⟩

theorem redeemAssets64_succeeds (vS vA sh S A : UInt64) (s : SvmState)
    (hS : S.toNat + vS.toNat < 2 ^ 64) (hA : A.toNat + vA.toNat < 2 ^ 64)
    (hSPos : 0 < S.toNat + vS.toNat)
    (hNoOv : redeemAssets ⟨vS.toNat, vA.toNat⟩ sh.toNat S.toNat A.toNat < 2 ^ 64)
    (hSp : 8 ≤ s.stackSp.toNat) :
    ∃ q s', redeemAssets64 vS vA sh S A s = .ok q s' ∧
      q.toNat = redeemAssets ⟨vS.toNat, vA.toNat⟩ sh.toNat S.toNat A.toNat := by
  let q := UInt64.ofNat (redeemAssets ⟨vS.toNat, vA.toNat⟩ sh.toNat S.toNat A.toNat)
  have hq : q.toNat = redeemAssets ⟨vS.toNat, vA.toNat⟩ sh.toNat S.toNat A.toNat := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hNoOv
  have ⟨s', hOk⟩ := (redeemAssets64_no_overflow_iff vS vA sh S A q s hSp).mpr
    ⟨hS, hA, hSPos, hNoOv, hq⟩
  exact ⟨q, s', hOk, hq⟩

theorem burnSharesForAssets64_succeeds (vS vA a S A : UInt64) (s : SvmState)
    (hS : S.toNat + vS.toNat < 2 ^ 64) (hA : A.toNat + vA.toNat < 2 ^ 64)
    (hAPos : 0 < A.toNat + vA.toNat)
    (hNoOv : burnSharesForAssets ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat < 2 ^ 64)
    (hSp : 8 ≤ s.stackSp.toNat) :
    ∃ q s', burnSharesForAssets64 vS vA a S A s = .ok q s' ∧
      q.toNat = burnSharesForAssets ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat := by
  let q := UInt64.ofNat (burnSharesForAssets ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat)
  have hq : q.toNat = burnSharesForAssets ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hNoOv
  have ⟨s', hOk⟩ := (burnSharesForAssets64_no_overflow_iff vS vA a S A q s hSp).mpr
    ⟨hS, hA, hAPos, hNoOv, hq⟩
  exact ⟨q, s', hOk, hq⟩

/-- Compiled `UInt64` deposit-then-redeem roundtrip yields `out.toNat ≤ a.toNat`. -/
theorem mintShares64_roundtrip_redeemAssets64_le (vS vA a S A m out : UInt64)
    (s s1 s2 : SvmState) (hSp1 : 8 ≤ s.stackSp.toNat) (hSp2 : 8 ≤ s1.stackSp.toNat)
    (hMint : mintShares64 vS vA a S A s = .ok m s1)
    (hSAdd : S.toNat + m.toNat < 2 ^ 64) (hAAdd : A.toNat + a.toNat < 2 ^ 64)
    (hRed : redeemAssets64 vS vA m (S + m) (A + a) s1 = .ok out s2) :
    out.toNat ≤ a.toNat := by
  have hm := ((mintShares64_no_overflow_iff vS vA a S A m s hSp1).mp ⟨s1, hMint⟩).2.2.2.2
  have ho := ((redeemAssets64_no_overflow_iff vS vA m (S + m) (A + a) out s1 hSp2).mp
    ⟨s2, hRed⟩).2.2.2.2
  rw [ho, u64_add_toNat_noWrap hSAdd, u64_add_toNat_noWrap hAAdd, hm]
  exact roundtrip_deposit_withdraw_le ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat

/-- Product bound ensuring `mulDivFloor64` succeeds without overflow: `a * b < 2^64 * d`. -/
theorem mulDivFloor64_u64_exact_of_prod_lt (a b d : UInt64) (s : SvmState)
    (hd : 0 < d.toNat) (hProd : a.toNat * b.toNat < 2 ^ 64 * d.toNat)
    (hSp : StackRoom s 8) :
    ∃ q s', mulDivFloor64 a b d s = .ok q s' ∧ q.toNat = a.toNat * b.toNat / d.toNat :=
  mulDivFloor64_succeeds a b d s (fun hz => by subst hz; exact Nat.lt_irrefl 0 hd)
    (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d.toNat (2 ^ 64)]; exact hProd)) hSp

/-- Product bound ensuring `mulDivCeil64` succeeds without overflow: `a * b ≤ (2^64 - 1) * d`. -/
theorem mulDivCeil64_u64_exact_of_prod_le (a b d : UInt64) (s : SvmState)
    (hd : 0 < d.toNat) (hProd : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * d.toNat)
    (hSp : StackRoom s 8) :
    ∃ q s', mulDivCeil64 a b d s = .ok q s' ∧
      q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  have hNum : a.toNat * b.toNat + d.toNat - 1 < 2 ^ 64 * d.toNat := by
    have hEq : 2 ^ 64 * d.toNat = (2 ^ 64 - 1) * d.toNat + d.toNat := by
      rw [show (2 ^ 64 : Nat) = (2 ^ 64 - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  exact mulDivCeil64_succeeds a b d s (fun hz => by subst hz; exact Nat.lt_irrefl 0 hd)
    (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d.toNat (2 ^ 64)]; exact hNum)) hSp

/-! ### 3. Generic Interleaved `SharePoolStep` & `SharePoolTrace` -/

/-- Abstract share-pool state `(totalShares, totalAssets)`. -/
structure PoolState where
  totalShares : Nat
  totalAssets : Nat
  deriving DecidableEq, Repr

/-- Non-decreasing backing per virtual share from `s0` to `s1`:
    `(s0.totalAssets + vA) * (s1.totalShares + vS) ≤ (s1.totalAssets + vA) * (s0.totalShares + vS)`. -/
def RatioLe (cfg : PoolConfig) (s0 s1 : PoolState) : Prop :=
  (s0.totalAssets + cfg.vAssets) * (s1.totalShares + cfg.vShares) ≤
  (s1.totalAssets + cfg.vAssets) * (s0.totalShares + cfg.vShares)

theorem RatioLe.refl (cfg : PoolConfig) (s : PoolState) : RatioLe cfg s s := Nat.le_refl _

theorem RatioLe.trans {cfg : PoolConfig} {s0 s1 s2 : PoolState}
    (hS1 : 0 < s1.totalShares + cfg.vShares)
    (h01 : RatioLe cfg s0 s1) (h12 : RatioLe cfg s1 s2) : RatioLe cfg s0 s2 :=
  SharePool.nav_monotone_trans h01 h12 hS1

/-- Share backing is at least the virtual-offset ratio (`totalShares * vA ≤ totalAssets * vS`),
    guaranteeing real assets always cover all real redemptions without virtual shortfall. -/
def BackingGeVirtual (cfg : PoolConfig) (st : PoolState) : Prop :=
  st.totalShares * cfg.vAssets ≤ st.totalAssets * cfg.vShares

theorem BackingGeVirtual.iff_eff (cfg : PoolConfig) (st : PoolState) :
    BackingGeVirtual cfg st ↔
      (st.totalShares + cfg.vShares) * cfg.vAssets ≤
      (st.totalAssets + cfg.vAssets) * cfg.vShares := by
  unfold BackingGeVirtual
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm cfg.vAssets cfg.vShares]
  omega

theorem BackingGeVirtual.of_ratioLe {cfg : PoolConfig} {s0 s1 : PoolState}
    (hS0 : 0 < s0.totalShares + cfg.vShares)
    (hBack0 : BackingGeVirtual cfg s0) (hRat : RatioLe cfg s0 s1) :
    BackingGeVirtual cfg s1 := by
  rw [BackingGeVirtual.iff_eff] at hBack0 ⊢
  have hMul : (s1.totalShares + cfg.vShares) * cfg.vAssets * (s0.totalShares + cfg.vShares) ≤
      (s1.totalAssets + cfg.vAssets) * cfg.vShares * (s0.totalShares + cfg.vShares) := by
    calc (s1.totalShares + cfg.vShares) * cfg.vAssets * (s0.totalShares + cfg.vShares)
        = ((s0.totalShares + cfg.vShares) * cfg.vAssets) * (s1.totalShares + cfg.vShares) := by ac_rfl
      _ ≤ ((s0.totalAssets + cfg.vAssets) * cfg.vShares) * (s1.totalShares + cfg.vShares) :=
          Nat.mul_le_mul_right _ hBack0
      _ = ((s0.totalAssets + cfg.vAssets) * (s1.totalShares + cfg.vShares)) * cfg.vShares := by ac_rfl
      _ ≤ ((s1.totalAssets + cfg.vAssets) * (s0.totalShares + cfg.vShares)) * cfg.vShares :=
          Nat.mul_le_mul_right _ hRat
      _ = (s1.totalAssets + cfg.vAssets) * cfg.vShares * (s0.totalShares + cfg.vShares) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hMul hS0

/-- Generic single-step transition of a virtual-offset share pool interleaved with external
    asset updates governed by `Ext : PoolState → Nat → Prop`. -/
inductive SharePoolStep (cfg : PoolConfig) (Ext : PoolState → Nat → Prop) :
    PoolState → PoolState → Prop where
  | deposit (st : PoolState) (assets : Nat)
      (hNav : 0 < st.totalAssets + cfg.vAssets) :
      SharePoolStep cfg Ext st
        { totalShares := st.totalShares + mintShares cfg assets st.totalShares st.totalAssets
          totalAssets := st.totalAssets + assets }
  | withdraw (st : PoolState) (shares payout : Nat)
      (hSh : shares ≤ st.totalShares)
      (hPos' : 0 < st.totalShares - shares + cfg.vShares)
      (hPay : payout ≤ redeemAssets cfg shares st.totalShares st.totalAssets)
      (hSol : payout ≤ st.totalAssets) :
      SharePoolStep cfg Ext st
        { totalShares := st.totalShares - shares
          totalAssets := st.totalAssets - payout }
  | externalGain (st : PoolState) (delta : Nat) :
      SharePoolStep cfg Ext st
        { totalShares := st.totalShares
          totalAssets := st.totalAssets + delta }
  | externalCashDelta (st : PoolState) (newAssets : Nat)
      (hExt : Ext st newAssets) :
      SharePoolStep cfg Ext st
        { totalShares := st.totalShares
          totalAssets := newAssets }

/-- Reflexive-transitive closure of `SharePoolStep`. -/
inductive SharePoolTrace (cfg : PoolConfig) (Ext : PoolState → Nat → Prop) :
    PoolState → PoolState → Prop where
  | refl (st : PoolState) : SharePoolTrace cfg Ext st st
  | step {s0 s1 s2 : PoolState} :
      SharePoolTrace cfg Ext s0 s1 →
      SharePoolStep cfg Ext s1 s2 →
      SharePoolTrace cfg Ext s0 s2

theorem SharePoolTrace.single {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    {s0 s1 : PoolState} (h : SharePoolStep cfg Ext s0 s1) :
    SharePoolTrace cfg Ext s0 s1 :=
  .step (.refl s0) h

theorem SharePoolTrace.trans {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    {s0 s1 s2 : PoolState} (h01 : SharePoolTrace cfg Ext s0 s1)
    (h12 : SharePoolTrace cfg Ext s1 s2) :
    SharePoolTrace cfg Ext s0 s2 := by
  induction h12 with
  | refl => exact h01
  | step _ hSt ih => exact .step ih hSt

theorem SharePoolTrace.pos_shares {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    {s0 s1 : PoolState} (hS0 : 0 < s0.totalShares + cfg.vShares)
    (hTr : SharePoolTrace cfg Ext s0 s1) :
    0 < s1.totalShares + cfg.vShares := by
  induction hTr with
  | refl => exact hS0
  | step _ hSt ih =>
    cases hSt with
    | deposit assets _ => exact Nat.lt_of_lt_of_le ih (by dsimp; omega)
    | withdraw _ _ _ hPos' _ _ => exact hPos'
    | externalGain _ => exact ih
    | externalCashDelta _ _ => exact ih

/-- Single-step ratio preservation when `Ext` is non-decreasing in `totalAssets`. -/
theorem step_preserves_ratio {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    (hExtNonNeg : ∀ st newA, Ext st newA → st.totalAssets ≤ newA)
    {s0 s1 : PoolState} (hS0 : 0 < s0.totalShares + cfg.vShares)
    (hSt : SharePoolStep cfg Ext s0 s1) :
    0 < s1.totalShares + cfg.vShares ∧ RatioLe cfg s0 s1 := by
  cases hSt with
  | deposit assets _ =>
    exact ⟨Nat.lt_of_lt_of_le hS0 (by dsimp; omega),
      deposit_preserves_ratio_ge cfg assets s0.totalShares s0.totalAssets⟩
  | withdraw shares payout hSh hPos' hPay _ =>
    exact ⟨hPos', withdraw_capped_preserves_ratio_ge cfg shares s0.totalShares s0.totalAssets
      payout hSh hS0 hPay⟩
  | externalGain delta =>
    exact ⟨hS0, Nat.mul_le_mul_right _ (by dsimp; omega)⟩
  | externalCashDelta newAssets hExt =>
    have hLe := hExtNonNeg s0 newAssets hExt
    exact ⟨hS0, Nat.mul_le_mul_right _ (by dsimp; omega)⟩

/-- **Trace-Level Backing Ratio Monotonicity (`trace_ratio_monotone`)**:
    Across any interleaved sequence of deposits, withdrawals, non-negative external gains,
    and non-negative `externalCashDelta` steps, virtual-share backing `(A + vA) / (S + vS)`
    never decreases. -/
theorem trace_ratio_monotone {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    (hExtNonNeg : ∀ st newA, Ext st newA → st.totalAssets ≤ newA)
    {s0 s1 : PoolState} (hS0 : 0 < s0.totalShares + cfg.vShares)
    (hTr : SharePoolTrace cfg Ext s0 s1) :
    0 < s1.totalShares + cfg.vShares ∧ RatioLe cfg s0 s1 := by
  induction hTr with
  | refl => exact ⟨hS0, RatioLe.refl cfg s0⟩
  | step _ hSt ih =>
    have ⟨hS1, hR01⟩ := ih
    have ⟨hS2, hR12⟩ := step_preserves_ratio hExtNonNeg hS1 hSt
    exact ⟨hS2, RatioLe.trans hS1 hR01 hR12⟩

/-- **General Ratio-Floor Trace Preservation (`trace_ratio_floor_preserved`)**:
    For an arbitrary `Ext` (including bounded losses/fronting), if `Ext` preserves a
    ratio floor `num * (st.totalShares + vS) ≤ den * (st.totalAssets + vA)`, then EVERY
    interleaved `SharePoolTrace` of deposits, withdrawals, gains, and `Ext` steps preserves
    that exact floor! -/
theorem trace_ratio_floor_preserved {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    (num den : Nat)
    (hExtFloor : ∀ st newA,
      num * (st.totalShares + cfg.vShares) ≤ den * (st.totalAssets + cfg.vAssets) →
      Ext st newA →
      num * (st.totalShares + cfg.vShares) ≤ den * (newA + cfg.vAssets))
    {s0 s1 : PoolState} (hS0 : 0 < s0.totalShares + cfg.vShares)
    (hFloor0 : num * (s0.totalShares + cfg.vShares) ≤ den * (s0.totalAssets + cfg.vAssets))
    (hTr : SharePoolTrace cfg Ext s0 s1) :
    0 < s1.totalShares + cfg.vShares ∧
    num * (s1.totalShares + cfg.vShares) ≤ den * (s1.totalAssets + cfg.vAssets) := by
  have chainStep {st st' : PoolState} (hSt : 0 < st.totalShares + cfg.vShares)
      (hF : num * (st.totalShares + cfg.vShares) ≤ den * (st.totalAssets + cfg.vAssets))
      (hR : RatioLe cfg st st') :
      num * (st'.totalShares + cfg.vShares) ≤ den * (st'.totalAssets + cfg.vAssets) := by
    have hMul : num * (st'.totalShares + cfg.vShares) * (st.totalShares + cfg.vShares) ≤
        den * (st'.totalAssets + cfg.vAssets) * (st.totalShares + cfg.vShares) := by
      calc num * (st'.totalShares + cfg.vShares) * (st.totalShares + cfg.vShares)
          = (num * (st.totalShares + cfg.vShares)) * (st'.totalShares + cfg.vShares) := by ac_rfl
        _ ≤ (den * (st.totalAssets + cfg.vAssets)) * (st'.totalShares + cfg.vShares) :=
            Nat.mul_le_mul_right _ hF
        _ = den * ((st.totalAssets + cfg.vAssets) * (st'.totalShares + cfg.vShares)) := by ac_rfl
        _ ≤ den * ((st'.totalAssets + cfg.vAssets) * (st.totalShares + cfg.vShares)) :=
            Nat.mul_le_mul_left den hR
        _ = den * (st'.totalAssets + cfg.vAssets) * (st.totalShares + cfg.vShares) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hMul hSt
  induction hTr with
  | refl => exact ⟨hS0, hFloor0⟩
  | @step s1 _ _ hSt ih =>
    have ⟨hS1, hF1⟩ := ih
    cases hSt with
    | deposit assets _ =>
      exact ⟨Nat.lt_of_lt_of_le hS1 (by dsimp; omega),
        chainStep hS1 hF1 (deposit_preserves_ratio_ge cfg assets s1.totalShares s1.totalAssets)⟩
    | withdraw shares payout hSh hPos' hPay _ =>
      exact ⟨hPos', chainStep hS1 hF1
        (withdraw_capped_preserves_ratio_ge cfg shares s1.totalShares s1.totalAssets
          payout hSh hS1 hPay)⟩
    | externalGain delta =>
      exact ⟨hS1, chainStep hS1 hF1 (Nat.mul_le_mul_right _ (by dsimp; omega))⟩
    | externalCashDelta newAssets hExt =>
      exact ⟨hS1, hExtFloor s1 newAssets hF1 hExt⟩

/-- `BackingGeVirtual` is preserved across any non-dilutive `SharePoolTrace`. -/
theorem trace_preserves_backing_ge_virtual {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    (hExtNonNeg : ∀ st newA, Ext st newA → st.totalAssets ≤ newA)
    {s0 s1 : PoolState} (hS0 : 0 < s0.totalShares + cfg.vShares)
    (hBack0 : BackingGeVirtual cfg s0) (hTr : SharePoolTrace cfg Ext s0 s1) :
    0 < s1.totalShares + cfg.vShares ∧ BackingGeVirtual cfg s1 := by
  have ⟨hS1, hRat⟩ := trace_ratio_monotone hExtNonNeg hS0 hTr
  exact ⟨hS1, BackingGeVirtual.of_ratioLe hS0 hBack0 hRat⟩

/-- **Late-Depositor Cash Floor Under Bounded External Loss (`late_depositor_cash_floor_with_loss_bound`)**:
    A depositor entering at `s0` with `amount` receives `minted = mintShares cfg amount s0.S s0.A`,
    transitioning `s0 → s1`. After ANY trace `s1 → s2` preserving a `retained / scale` ratio
    floor relative to `s0`, redeeming `minted` at `s2` yields `payout` satisfying:
    1. `minted * (s0.A + vA) * retained / (scale * (s0.S + vS)) ≤ payout`;
    2. `amount * retained * (s0.S + vS) < (payout + 1) * scale * (s0.S + vS) + retained * (s0.A + vA)`;
    3. `k ≤ minted → k * amount * retained / ((k + 1) * scale) ≤ payout`. -/
theorem late_depositor_cash_floor_with_loss_bound
    (cfg : PoolConfig) {Ext : PoolState → Nat → Prop}
    {s0 s2 : PoolState} (amount retained scale : Nat)
    (hS0 : 0 < s0.totalShares + cfg.vShares) (hA0 : 0 < s0.totalAssets + cfg.vAssets)
    (hScale : 0 < scale)
    (hExtFloor : ∀ st newA,
      ((s0.totalAssets + cfg.vAssets) * retained) * (st.totalShares + cfg.vShares) ≤
        (scale * (s0.totalShares + cfg.vShares)) * (st.totalAssets + cfg.vAssets) →
      Ext st newA →
      ((s0.totalAssets + cfg.vAssets) * retained) * (st.totalShares + cfg.vShares) ≤
        (scale * (s0.totalShares + cfg.vShares)) * (newA + cfg.vAssets))
    (hEntryFloor : retained ≤ scale)
    (hTr : SharePoolTrace cfg Ext
      { totalShares := s0.totalShares + mintShares cfg amount s0.totalShares s0.totalAssets
        totalAssets := s0.totalAssets + amount } s2) :
    let minted := mintShares cfg amount s0.totalShares s0.totalAssets
    let payout := redeemAssets cfg minted s2.totalShares s2.totalAssets
    0 < s2.totalShares + cfg.vShares ∧
    (minted * (s0.totalAssets + cfg.vAssets) * retained) /
      (scale * (s0.totalShares + cfg.vShares)) ≤ payout ∧
    amount * retained * (s0.totalShares + cfg.vShares) <
      (payout + 1) * scale * (s0.totalShares + cfg.vShares) +
        retained * (s0.totalAssets + cfg.vAssets) ∧
    (∀ k, k ≤ minted → k * amount * retained / ((k + 1) * scale) ≤ payout) := by
  intro minted payout
  let S0 := s0.totalShares + cfg.vShares
  let A0 := s0.totalAssets + cfg.vAssets
  let S2 := s2.totalShares + cfg.vShares
  let A2 := s2.totalAssets + cfg.vAssets
  let s1 : PoolState := { totalShares := s0.totalShares + minted, totalAssets := s0.totalAssets + amount }
  have hEntryRat : RatioLe cfg s0 s1 := deposit_preserves_ratio_ge cfg amount s0.totalShares s0.totalAssets
  have hF1 : (A0 * retained) * (s1.totalShares + cfg.vShares) ≤
      (scale * S0) * (s1.totalAssets + cfg.vAssets) := by
    have h1 : (A0 * retained) * (s1.totalShares + cfg.vShares) ≤
        (A0 * scale) * (s1.totalShares + cfg.vShares) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hEntryFloor)
    have h2 : (A0 * scale) * (s1.totalShares + cfg.vShares) =
        scale * (A0 * (s1.totalShares + cfg.vShares)) := by ac_rfl
    have h3 : scale * (A0 * (s1.totalShares + cfg.vShares)) ≤
        scale * ((s1.totalAssets + cfg.vAssets) * S0) :=
      Nat.mul_le_mul_left scale hEntryRat
    have h4 : scale * ((s1.totalAssets + cfg.vAssets) * S0) =
        (scale * S0) * (s1.totalAssets + cfg.vAssets) := by ac_rfl
    omega
  have ⟨hS2, hF2⟩ := trace_ratio_floor_preserved (A0 * retained) (scale * S0) hExtFloor
    (by dsimp [s1]; omega) hF1 hTr
  change (A0 * retained) * S2 ≤ (scale * S0) * A2 at hF2
  have hMintSand := (mintShares_exact_sandwich cfg amount s0.totalShares s0.totalAssets hA0).2
  change amount * S0 < (minted + 1) * A0 at hMintSand
  have hPaySand := (redeemAssets_exact_sandwich cfg minted s2.totalShares s2.totalAssets hS2).2
  change minted * A2 < (payout + 1) * S2 at hPaySand
  have hPayoutFloor : (minted * A0 * retained) / (scale * S0) ≤ payout := by
    have hF2' : (A0 * retained) * S2 ≤ A2 * (scale * S0) := by
      simpa only [Nat.mul_comm (scale * S0) A2] using hF2
    have hRed := SharePool.nav_monotone_implies_redemption_monotone minted
      (Nat.mul_pos hScale hS0) hS2 hF2'
    simpa only [SharePool.redemptionOf, Nat.mul_assoc, S0, A0, S2, A2, payout, redeemAssets]
      using hRed
  rcases Nat.eq_zero_or_pos retained with hRet0 | hRetPos
  · refine ⟨hS2, hPayoutFloor, ?_, fun k _ => ?_⟩
    · simp only [hRet0, Nat.mul_zero, Nat.zero_mul]
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hScale) hS0
    · simp [hRet0]
  have hAmtBound : amount * retained * S0 < (payout + 1) * scale * S0 + retained * A0 := by
    have hE1 : ((minted + 1) * A0) * retained * S2 =
        minted * ((A0 * retained) * S2) + retained * A0 * S2 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul]
      congr 1 <;> ac_rfl
    have hE2 : ((payout + 1) * S2) * (scale * S0) + retained * A0 * S2 =
        ((payout + 1) * scale * S0 + retained * A0) * S2 := by
      calc ((payout + 1) * S2) * (scale * S0) + retained * A0 * S2
          = ((payout + 1) * scale * S0) * S2 + (retained * A0) * S2 := by ac_rfl
        _ = ((payout + 1) * scale * S0 + retained * A0) * S2 := (Nat.add_mul _ _ _).symm
    have hMul : amount * retained * S0 * S2 < ((payout + 1) * scale * S0 + retained * A0) * S2 := by
      calc amount * retained * S0 * S2
          = (amount * S0) * retained * S2 := by ac_rfl
        _ < ((minted + 1) * A0) * retained * S2 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hMintSand hRetPos) hS2
        _ = minted * ((A0 * retained) * S2) + retained * A0 * S2 := hE1
        _ ≤ minted * ((scale * S0) * A2) + retained * A0 * S2 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left minted hF2) _
        _ = (minted * A2) * (scale * S0) + retained * A0 * S2 := by ac_rfl
        _ < ((payout + 1) * S2) * (scale * S0) + retained * A0 * S2 :=
            Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hPaySand (Nat.mul_pos hScale hS0)) _
        _ = ((payout + 1) * scale * S0 + retained * A0) * S2 := hE2
    exact Nat.lt_of_mul_lt_mul_right hMul
  refine ⟨hS2, hPayoutFloor, hAmtBound, fun k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · simp
  have hRatio : k * (minted + 1) ≤ minted * (k + 1) := by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_comm k minted]
    exact Nat.add_le_add_left hk _
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.succ_pos k) hScale)).mpr
  apply Nat.lt_of_mul_lt_mul_right (a := S0 * S2)
  calc k * amount * retained * (S0 * S2)
      = k * (amount * S0) * retained * S2 := by ac_rfl
    _ < k * ((minted + 1) * A0) * retained * S2 :=
        Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hMintSand hkPos) hRetPos) hS2
    _ = (k * (minted + 1)) * ((A0 * retained) * S2) := by ac_rfl
    _ ≤ (minted * (k + 1)) * ((scale * S0) * A2) := Nat.mul_le_mul hRatio hF2
    _ = (minted * A2) * ((k + 1) * scale * S0) := by ac_rfl
    _ < ((payout + 1) * S2) * ((k + 1) * scale * S0) :=
        Nat.mul_lt_mul_of_pos_right hPaySand (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) hScale) hS0)
    _ = (payout + 1) * ((k + 1) * scale) * (S0 * S2) := by ac_rfl

/-- **Late-Depositor Cash Floor (`late_depositor_cash_floor`)**:
    Across ANY interleaved `SharePoolTrace` of deposits, withdrawals, non-negative external
    gains, and non-negative `externalCashDelta` steps after depositing `amount` at `s0`,
    redeeming the minted shares at `s2` recovers `payout` satisfying:
    1. Entry-time redemption value never drops:
       `redeemAssets cfg minted s0.totalShares s0.totalAssets ≤ payout`;
    2. Exact virtual-offset rounding bound:
       `amount * (s0.totalShares + vS) < (payout + 1) * (s0.totalShares + vS) + (s0.totalAssets + vA)`;
    3. At most 1 atom rounding error when `s0.totalAssets + vA ≤ s0.totalShares + vS`:
       `amount ≤ payout + 1`;
    4. Slippage-guarded floor: `k ≤ minted → k * amount / (k + 1) ≤ payout`. -/
theorem late_depositor_cash_floor
    (cfg : PoolConfig) {Ext : PoolState → Nat → Prop}
    (hExtNonNeg : ∀ st newA, Ext st newA → st.totalAssets ≤ newA)
    {s0 s2 : PoolState} (amount : Nat)
    (hS0 : 0 < s0.totalShares + cfg.vShares) (hA0 : 0 < s0.totalAssets + cfg.vAssets)
    (hTr : SharePoolTrace cfg Ext
      { totalShares := s0.totalShares + mintShares cfg amount s0.totalShares s0.totalAssets
        totalAssets := s0.totalAssets + amount } s2) :
    let minted := mintShares cfg amount s0.totalShares s0.totalAssets
    let payout := redeemAssets cfg minted s2.totalShares s2.totalAssets
    0 < s2.totalShares + cfg.vShares ∧
    redeemAssets cfg minted s0.totalShares s0.totalAssets ≤ payout ∧
    amount * (s0.totalShares + cfg.vShares) <
      (payout + 1) * (s0.totalShares + cfg.vShares) + (s0.totalAssets + cfg.vAssets) ∧
    (s0.totalAssets + cfg.vAssets ≤ s0.totalShares + cfg.vShares → amount ≤ payout + 1) ∧
    (∀ k, k ≤ minted → k * amount / (k + 1) ≤ payout) := by
  have hExtFloor : ∀ st newA,
      ((s0.totalAssets + cfg.vAssets) * 1) * (st.totalShares + cfg.vShares) ≤
        (1 * (s0.totalShares + cfg.vShares)) * (st.totalAssets + cfg.vAssets) →
      Ext st newA →
      ((s0.totalAssets + cfg.vAssets) * 1) * (st.totalShares + cfg.vShares) ≤
        (1 * (s0.totalShares + cfg.vShares)) * (newA + cfg.vAssets) := fun st newA hF hE =>
    Nat.le_trans hF (Nat.mul_le_mul_left _ (by have := hExtNonNeg st newA hE; omega))
  have hGen := late_depositor_cash_floor_with_loss_bound cfg amount 1 1 hS0 hA0 (by decide)
    hExtFloor (Nat.le_refl 1) hTr
  dsimp only at hGen ⊢
  simp only [Nat.mul_one, Nat.one_mul] at hGen
  refine ⟨hGen.1, hGen.2.1, hGen.2.2.1, fun hPrice => ?_, hGen.2.2.2⟩
  have hBound := hGen.2.2.1
  have h2 : 2 * (s0.totalShares + cfg.vShares) =
      1 * (s0.totalShares + cfg.vShares) + (s0.totalShares + cfg.vShares) := by omega
  have hExp : (redeemAssets cfg (mintShares cfg amount s0.totalShares s0.totalAssets)
        s2.totalShares s2.totalAssets + 2) * (s0.totalShares + cfg.vShares) =
      (redeemAssets cfg (mintShares cfg amount s0.totalShares s0.totalAssets)
        s2.totalShares s2.totalAssets + 1) * (s0.totalShares + cfg.vShares) +
        (s0.totalShares + cfg.vShares) := by
    rw [Nat.add_mul, Nat.add_mul, h2]; omega
  have h1 : amount * (s0.totalShares + cfg.vShares) <
      (redeemAssets cfg (mintShares cfg amount s0.totalShares s0.totalAssets)
        s2.totalShares s2.totalAssets + 2) * (s0.totalShares + cfg.vShares) := by
    omega
  have := Nat.lt_of_mul_lt_mul_right h1
  omega

/-- **Pool Solvency Invariant (`pool_solvent_invariant`)**:
    Whenever `0 < st.totalShares + vS` and `BackingGeVirtual cfg st` (`S * vA ≤ A * vS`),
    for ANY list of shareholder claims summing to `≤ st.totalShares`, the sum of all
    individual floored redemptions never exceeds real `st.totalAssets` (zero over-withdrawal). -/
theorem pool_solvent_invariant (cfg : PoolConfig) (st : PoolState) (claims : List Nat)
    (hS : 0 < st.totalShares + cfg.vShares)
    (hBack : BackingGeVirtual cfg st)
    (hSum : claims.sum ≤ st.totalShares) :
    (claims.map (fun sh => redeemAssets cfg sh st.totalShares st.totalAssets)).sum ≤
      st.totalAssets := by
  have hMul : (claims.map (fun sh => redeemAssets cfg sh st.totalShares st.totalAssets)).sum *
      (st.totalShares + cfg.vShares) ≤ st.totalAssets * (st.totalShares + cfg.vShares) := by
    calc (claims.map (fun sh => redeemAssets cfg sh st.totalShares st.totalAssets)).sum *
          (st.totalShares + cfg.vShares)
        ≤ claims.sum * (st.totalAssets + cfg.vAssets) :=
          sum_mulDivNat_le claims (st.totalAssets + cfg.vAssets) (st.totalShares + cfg.vShares)
      _ ≤ st.totalShares * (st.totalAssets + cfg.vAssets) := Nat.mul_le_mul_right _ hSum
      _ = st.totalShares * st.totalAssets + st.totalShares * cfg.vAssets := Nat.mul_add _ _ _
      _ ≤ st.totalShares * st.totalAssets + st.totalAssets * cfg.vShares :=
          Nat.add_le_add_left hBack _
      _ = st.totalAssets * (st.totalShares + cfg.vShares) := by
          rw [Nat.mul_add, Nat.mul_comm st.totalAssets st.totalShares]
  exact Nat.le_of_mul_le_mul_right hMul hS

/-- Effective-asset solvency without requiring `BackingGeVirtual`: sum of floored claims
    summing to `≤ st.totalShares + vS` never exceeds `st.totalAssets + vA`. -/
theorem pool_solvent_invariant_eff (cfg : PoolConfig) (st : PoolState) (claims : List Nat)
    (hS : 0 < st.totalShares + cfg.vShares)
    (hSum : claims.sum ≤ st.totalShares + cfg.vShares) :
    (claims.map (fun sh => redeemAssets cfg sh st.totalShares st.totalAssets)).sum ≤
      st.totalAssets + cfg.vAssets :=
  SharePool.redemptionOf_sum_le_nav claims (st.totalShares + cfg.vShares)
    (st.totalAssets + cfg.vAssets) hS hSum

/-- Trace-level solvency: any non-dilutive `SharePoolTrace` from a state satisfying
    `BackingGeVirtual` (e.g. genesis `(0, 0)`) preserves `pool_solvent_invariant` at the
    terminal state. -/
theorem pool_solvent_after_trace (cfg : PoolConfig) {Ext : PoolState → Nat → Prop}
    (hExtNonNeg : ∀ st newA, Ext st newA → st.totalAssets ≤ newA)
    {s0 s1 : PoolState} (claims : List Nat)
    (hS0 : 0 < s0.totalShares + cfg.vShares) (hBack0 : BackingGeVirtual cfg s0)
    (hTr : SharePoolTrace cfg Ext s0 s1) (hSum : claims.sum ≤ s1.totalShares) :
    (claims.map (fun sh => redeemAssets cfg sh s1.totalShares s1.totalAssets)).sum ≤
      s1.totalAssets := by
  have ⟨hS1, hBack1⟩ := trace_preserves_backing_ge_virtual hExtNonNeg hS0 hBack0 hTr
  exact pool_solvent_invariant cfg s1 claims hS1 hBack1 hSum

/-- Bridge from `SharePool.ReceiptPoolBounded` on `Chain` to `SharePoolMath.pool_solvent_invariant`:
    for any `Nodup` list of live receipts of a live pool satisfying `BackingGeVirtual`, the sum of
    individual virtual-offset redemptions never exceeds real `assets`. -/
theorem receiptPoolBounded_virtual_solvent
    {isPool isPoolOrClosed : ChainAcct → Prop} {poolTotalShares : ChainAcct → Nat}
    {isReceipt : Pubkey → ChainAcct → Prop} {receiptShares : ChainAcct → Nat}
    {poolKey : Pubkey} {c : Chain} {pAcct : ChainAcct}
    (cfg : PoolConfig) (rKeys : List Pubkey) (assets : Nat)
    (hBnd : SharePool.ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares
      isReceipt receiptShares poolKey c)
    (hNodup : rKeys.Nodup) (hPool : c.accts poolKey = some pAcct) (hLiveP : isPool pAcct)
    (hAll : ∀ rKey ∈ rKeys, ∃ rAcct, c.accts rKey = some rAcct ∧ isReceipt poolKey rAcct)
    (hS : 0 < poolTotalShares pAcct + cfg.vShares)
    (hBack : BackingGeVirtual cfg ⟨poolTotalShares pAcct, assets⟩) :
    (rKeys.map (fun k =>
      redeemAssets cfg (receiptShares (c.acctOrEmpty k)) (poolTotalShares pAcct) assets)).sum ≤
      assets := by
  have hSum : (rKeys.map (fun k => receiptShares (c.acctOrEmpty k))).sum ≤
      poolTotalShares pAcct :=
    hBnd.2 rKeys pAcct hNodup hPool hLiveP hAll
  have hSolv := pool_solvent_invariant cfg ⟨poolTotalShares pAcct, assets⟩
    (rKeys.map (fun k => receiptShares (c.acctOrEmpty k))) hS hBack hSum
  simpa [List.map_map, Function.comp_def] using hSolv

/-- Exact asset-conservation ledger trace tracking cumulative deposits, withdrawals,
    external gains, and external inflows/outflows across `SharePoolStep` transitions. -/
inductive PoolLedgerTrace (cfg : PoolConfig) (Ext : PoolState → Nat → Prop) :
    PoolState → PoolState → Nat → Nat → Nat → Nat → Nat → Prop where
  | refl (st : PoolState) : PoolLedgerTrace cfg Ext st st 0 0 0 0 0
  | deposit {s0 s1 : PoolState} {dep wd gain extIn extOut assets : Nat}
      (hTr : PoolLedgerTrace cfg Ext s0 s1 dep wd gain extIn extOut)
      (hNav : 0 < s1.totalAssets + cfg.vAssets) :
      PoolLedgerTrace cfg Ext s0
        { totalShares := s1.totalShares + mintShares cfg assets s1.totalShares s1.totalAssets
          totalAssets := s1.totalAssets + assets }
        (dep + assets) wd gain extIn extOut
  | withdraw {s0 s1 : PoolState} {dep wd gain extIn extOut shares payout : Nat}
      (hTr : PoolLedgerTrace cfg Ext s0 s1 dep wd gain extIn extOut)
      (hSh : shares ≤ s1.totalShares) (hPos' : 0 < s1.totalShares - shares + cfg.vShares)
      (hPay : payout ≤ redeemAssets cfg shares s1.totalShares s1.totalAssets)
      (hSol : payout ≤ s1.totalAssets) :
      PoolLedgerTrace cfg Ext s0
        { totalShares := s1.totalShares - shares
          totalAssets := s1.totalAssets - payout }
        dep (wd + payout) gain extIn extOut
  | externalGain {s0 s1 : PoolState} {dep wd gain extIn extOut delta : Nat}
      (hTr : PoolLedgerTrace cfg Ext s0 s1 dep wd gain extIn extOut) :
      PoolLedgerTrace cfg Ext s0
        { totalShares := s1.totalShares
          totalAssets := s1.totalAssets + delta }
        dep wd (gain + delta) extIn extOut
  | externalCashDelta {s0 s1 : PoolState} {dep wd gain extIn extOut newAssets : Nat}
      (hTr : PoolLedgerTrace cfg Ext s0 s1 dep wd gain extIn extOut)
      (hExt : Ext s1 newAssets) :
      PoolLedgerTrace cfg Ext s0
        { totalShares := s1.totalShares
          totalAssets := newAssets }
        dep wd gain
        (extIn + (newAssets - s1.totalAssets))
        (extOut + (s1.totalAssets - newAssets))

theorem PoolLedgerTrace.toSharePoolTrace {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    {s0 s1 : PoolState} {dep wd gain extIn extOut : Nat}
    (h : PoolLedgerTrace cfg Ext s0 s1 dep wd gain extIn extOut) :
    SharePoolTrace cfg Ext s0 s1 := by
  induction h with
  | refl => exact .refl _
  | deposit _ hNav ih => exact .step ih (.deposit _ _ hNav)
  | withdraw _ hSh hPos' hPay hSol ih => exact .step ih (.withdraw _ _ _ hSh hPos' hPay hSol)
  | externalGain _ ih => exact .step ih (.externalGain _ _)
  | externalCashDelta _ hExt ih => exact .step ih (.externalCashDelta _ _ hExt)

/-- **Exact Trace Asset Conservation (`trace_asset_conservation`)**:
    Along any `PoolLedgerTrace`, `s0.totalAssets + dep + gain + extIn = s1.totalAssets + wd + extOut`,
    and cumulative withdrawals never exceed total available inflows. -/
theorem trace_asset_conservation {cfg : PoolConfig} {Ext : PoolState → Nat → Prop}
    {s0 s1 : PoolState} {dep wd gain extIn extOut : Nat}
    (h : PoolLedgerTrace cfg Ext s0 s1 dep wd gain extIn extOut) :
    s0.totalAssets + dep + gain + extIn = s1.totalAssets + wd + extOut ∧
    wd + extOut ≤ s0.totalAssets + dep + gain + extIn := by
  induction h with
  | refl => exact ⟨rfl, Nat.le_add_left _ _⟩
  | deposit _ _ ih => dsimp; omega
  | withdraw _ _ _ _ hSol ih => dsimp; omega
  | externalGain _ ih => dsimp; omega
  | externalCashDelta _ _ ih => dsimp; omega

/-! ### 4. Generic Delayed-Exit & Cooldown Receipt Theory (`ExitReceipt`) -/

/-- Generic delayed-exit and cooldown receipt state for vaults, insurance pools,
    and staking/LP receipts. -/
structure ExitReceipt where
  shares            : Nat
  startSlot         : Nat
  exitReqSlot       : Nat
  pendingExitShares : Nat
  minRewardSize     : Nat
  deriving DecidableEq, Repr

namespace ExitReceipt

/-- Fresh empty receipt with zero shares and zero pending exits. -/
def empty : ExitReceipt := ⟨0, 0, 0, 0, 0⟩

/-- Structural receipt invariant: pending exit shares and minimum reward size are bounded
    by owned shares, positive shares imply positive minimum size, and clearing pending
    shares clears `exitReqSlot`. -/
def inv (r : ExitReceipt) : Prop :=
  r.pendingExitShares ≤ r.shares ∧
  r.minRewardSize ≤ r.shares ∧
  (0 < r.shares → 0 < r.minRewardSize) ∧
  (r.pendingExitShares = 0 → r.exitReqSlot = 0)

/-- Duration of the current/last reward window `[startSlot, exitReqSlot]`. -/
@[inline] def rewardWindow (r : ExitReceipt) : Nat :=
  r.exitReqSlot - r.startSlot

/-- Active (non-queued) shares eligible to accrue reward slots. -/
@[inline] def activeShares (r : ExitReceipt) : Nat :=
  r.shares - r.pendingExitShares

/-- Deposit transition: increases shares, advances `startSlot := max r.startSlot curSlot`,
    and tracks the smallest active share balance held (`minRewardSize`). -/
def onDeposit (r : ExitReceipt) (mintSh curSlot : Nat) : ExitReceipt :=
  let newSh := r.shares + mintSh
  let newMin := if r.shares = 0 then newSh else min r.minRewardSize newSh
  { r with
    shares := newSh
    startSlot := max r.startSlot curSlot
    minRewardSize := newMin }

/-- Exit-request transition: when no exit is currently pending and `0 < reqSh ≤ r.shares`,
    locks `exitReqSlot := curSlot` and records `pendingExitShares := reqSh`. -/
def onRequestExit (r : ExitReceipt) (reqSh curSlot : Nat) : Option ExitReceipt :=
  if r.pendingExitShares = 0 ∧ 0 < reqSh ∧ reqSh ≤ r.shares then
    some { r with
      exitReqSlot := curSlot
      pendingExitShares := reqSh }
  else
    none

/-- Exit-cancellation transition: clears pending exit state and resets/advances
    `startSlot := max r.startSlot curSlot` so a fresh cooldown/reward window starts. -/
def onCancelExit (r : ExitReceipt) (curSlot : Nat) : ExitReceipt :=
  { r with
    startSlot := max r.startSlot curSlot
    exitReqSlot := 0
    pendingExitShares := 0 }

/-- Delayed exit execution: requires a pending exit, `0 < burnSh ≤ r.pendingExitShares`,
    `burnSh ≤ r.shares`, and `r.exitReqSlot + delay ≤ curSlot`. -/
def onExecuteExit (delay : Nat) (r : ExitReceipt) (burnSh curSlot : Nat) :
    Option ExitReceipt :=
  if 0 < r.pendingExitShares ∧ 0 < burnSh ∧ burnSh ≤ r.pendingExitShares ∧
     burnSh ≤ r.shares ∧ r.exitReqSlot + delay ≤ curSlot then
    let remSh := r.shares - burnSh
    let remPend := r.pendingExitShares - burnSh
    some {
      shares := remSh
      startSlot := r.startSlot
      exitReqSlot := if remPend = 0 then 0 else r.exitReqSlot
      pendingExitShares := remPend
      minRewardSize := if remSh = 0 then 0 else min r.minRewardSize remSh }
  else
    none

theorem empty_inv : empty.inv := by
  refine ⟨Nat.le_refl 0, Nat.le_refl 0, fun h => absurd h (Nat.lt_irrefl 0), fun _ => rfl⟩

theorem onDeposit_inv (r : ExitReceipt) (mintSh curSlot : Nat) (hInv : r.inv) :
    (r.onDeposit mintSh curSlot).inv := by
  obtain ⟨hPend, hMin, hPos, hReq⟩ := hInv
  unfold onDeposit inv
  dsimp only
  refine ⟨Nat.le_trans hPend (Nat.le_add_right _ _), ?_, ?_, hReq⟩
  · by_cases hz : r.shares = 0
    · simp [hz]
    · simp [hz, Nat.min_le_right]
  · intro hNewPos
    by_cases hz : r.shares = 0
    · simpa [hz] using hNewPos
    · simp only [hz, ↓reduceIte]
      have hOldPos := hPos (Nat.pos_of_ne_zero hz)
      exact Nat.lt_min.mpr ⟨hOldPos, hNewPos⟩

theorem onRequestExit_inv (r r' : ExitReceipt) (reqSh curSlot : Nat) (hInv : r.inv)
    (hOk : r.onRequestExit reqSh curSlot = some r') :
    r'.inv := by
  obtain ⟨_, hMin, hPos, _⟩ := hInv
  unfold onRequestExit at hOk
  split at hOk
  · rename_i hCond
    cases hOk
    exact ⟨hCond.2.2, hMin, hPos, fun hz => absurd hz (Nat.ne_of_gt hCond.2.1)⟩
  · cases hOk

theorem onCancelExit_inv (r : ExitReceipt) (curSlot : Nat) (hInv : r.inv) :
    (r.onCancelExit curSlot).inv := by
  obtain ⟨_, hMin, hPos, _⟩ := hInv
  exact ⟨Nat.zero_le _, hMin, hPos, fun _ => rfl⟩

theorem onExecuteExit_inv (delay : Nat) (r r' : ExitReceipt) (burnSh curSlot : Nat)
    (hInv : r.inv) (hOk : r.onExecuteExit delay burnSh curSlot = some r') :
    r'.inv := by
  obtain ⟨hPend, hMin, hPos, _⟩ := hInv
  unfold onExecuteExit at hOk
  split at hOk
  · rename_i hCond
    cases hOk
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only
      split
      · exact Nat.zero_le _
      · exact Nat.min_le_right _ _
    · intro hRemPos
      dsimp only at hRemPos ⊢
      have hNe : r.shares - burnSh ≠ 0 := Nat.ne_of_gt hRemPos
      simp only [hNe, ↓reduceIte]
      have hOldPos : 0 < r.shares := by omega
      exact Nat.lt_min.mpr ⟨hPos hOldPos, hRemPos⟩
    · intro hRemPend
      dsimp only at hRemPend ⊢
      simp [hRemPend]
  · cases hOk

/-- **Unified Invariant Preservation (`receipt_inv_preserved`)**:
    Every `ExitReceipt` transition (`onDeposit`, `onRequestExit`, `onCancelExit`,
    `onExecuteExit`) preserves `ExitReceipt.inv`. -/
theorem receipt_inv_preserved (delay : Nat) (r : ExitReceipt) (hInv : r.inv) :
    (∀ mintSh curSlot, (r.onDeposit mintSh curSlot).inv) ∧
    (∀ reqSh curSlot r', r.onRequestExit reqSh curSlot = some r' → r'.inv) ∧
    (∀ curSlot, (r.onCancelExit curSlot).inv) ∧
    (∀ burnSh curSlot r', r.onExecuteExit delay burnSh curSlot = some r' → r'.inv) :=
  ⟨fun m c => onDeposit_inv r m c hInv,
   fun req c r' h => onRequestExit_inv r r' req c hInv h,
   fun c => onCancelExit_inv r c hInv,
   fun b c r' h => onExecuteExit_inv delay r r' b c hInv h⟩

/-- **Burn Bounded by Pending Request (`exit_burn_le_pending`)**:
    Any succeeding `onExecuteExit` burns `0 < burnSh ≤ r.pendingExitShares ≤ r.shares`
    and decrements both `pendingExitShares` and `shares` identically. -/
theorem exit_burn_le_pending (delay : Nat) (r r' : ExitReceipt) (burnSh curSlot : Nat)
    (hOk : r.onExecuteExit delay burnSh curSlot = some r') :
    0 < burnSh ∧
    burnSh ≤ r.pendingExitShares ∧
    burnSh ≤ r.shares ∧
    r'.pendingExitShares + burnSh = r.pendingExitShares ∧
    r'.shares + burnSh = r.shares := by
  unfold onExecuteExit at hOk
  split at hOk
  · rename_i hCond
    cases hOk
    dsimp only
    exact ⟨hCond.2.1, hCond.2.2.1, hCond.2.2.2.1, Nat.sub_add_cancel hCond.2.2.1,
      Nat.sub_add_cancel hCond.2.2.2.1⟩
  · cases hOk

/-- Execution before `r.exitReqSlot + delay` is unconditionally rejected. -/
theorem onExecuteExit_lt_unlock_none (delay : Nat) (r : ExitReceipt) (burnSh execSlot : Nat)
    (hEarly : execSlot < r.exitReqSlot + delay) :
    r.onExecuteExit delay burnSh execSlot = none := by
  unfold onExecuteExit
  have hNot : ¬ (0 < r.pendingExitShares ∧ 0 < burnSh ∧ burnSh ≤ r.pendingExitShares ∧
      burnSh ≤ r.shares ∧ r.exitReqSlot + delay ≤ execSlot) := by omega
  simp only [hNot, ↓reduceIte]

/-- **Same-Slot / Pre-Cooldown Sandwich Impossibility (`no_same_slot_sandwich`)**:
    When `0 < delay`, requesting an exit at `reqSlot` and executing it in the same slot
    (or any `execSlot < reqSlot + delay`) is impossible. -/
theorem no_same_slot_sandwich (delay : Nat) (r r1 r2 : ExitReceipt)
    (reqSh burnSh reqSlot execSlot : Nat) (hDelay : 0 < delay)
    (hReq : r.onRequestExit reqSh reqSlot = some r1)
    (hExec : r1.onExecuteExit delay burnSh execSlot = some r2) :
    reqSlot + delay ≤ execSlot ∧ reqSlot < execSlot ∧ execSlot ≠ reqSlot := by
  have hReqSlot : r1.exitReqSlot = reqSlot := by
    unfold onRequestExit at hReq
    split at hReq
    · cases hReq; rfl
    · cases hReq
  unfold onExecuteExit at hExec
  split at hExec
  · rename_i hCond
    rw [hReqSlot] at hCond
    have hGate : reqSlot + delay ≤ execSlot := hCond.2.2.2.2
    exact ⟨hGate, by omega, by omega⟩
  · cases hExec

/-- Same-slot refusal: requesting at `reqSlot` with `0 < delay` makes `onExecuteExit`
    in `reqSlot` return `none`. -/
theorem onRequestExit_same_slot_execute_none (delay : Nat) (r r1 : ExitReceipt)
    (reqSh burnSh reqSlot : Nat) (hDelay : 0 < delay)
    (hReq : r.onRequestExit reqSh reqSlot = some r1) :
    r1.onExecuteExit delay burnSh reqSlot = none := by
  have hReqSlot : r1.exitReqSlot = reqSlot := by
    unfold onRequestExit at hReq
    split at hReq
    · cases hReq; rfl
    · cases hReq
  exact onExecuteExit_lt_unlock_none delay r1 burnSh reqSlot (by rw [hReqSlot]; omega)

theorem onExecuteExit_zero_pending_none (delay : Nat) (r : ExitReceipt) (burnSh curSlot : Nat)
    (hz : r.pendingExitShares = 0) :
    r.onExecuteExit delay burnSh curSlot = none := by
  unfold onExecuteExit
  have hNot : ¬ (0 < r.pendingExitShares ∧ 0 < burnSh ∧ burnSh ≤ r.pendingExitShares ∧
      burnSh ≤ r.shares ∧ r.exitReqSlot + delay ≤ curSlot) := by omega
  simp only [hNot, ↓reduceIte]

theorem onRequestExit_while_pending_none (r : ExitReceipt) (reqSh curSlot : Nat)
    (hPend : 0 < r.pendingExitShares) :
    r.onRequestExit reqSh curSlot = none := by
  unfold onRequestExit
  have hNot : ¬ (r.pendingExitShares = 0 ∧ 0 < reqSh ∧ reqSh ≤ r.shares) := by omega
  simp only [hNot, ↓reduceIte]

/-- **Reward Window & Active Size Cap (`reward_window_capped`)**:
    1. A deposit at `entrySlot` followed by `onRequestExit` at `reqSlot` bounds the active
       reward window by `r1.rewardWindow ≤ reqSlot - entrySlot` (and any `[a, b]` inside
       `[r1.startSlot, r1.exitReqSlot]` satisfies `b - a ≤ r1.rewardWindow ≤ reqSlot - entrySlot`);
    2. Canceling an exit at `entrySlot` resets `startSlot` so any subsequent `onRequestExit` at
       `reqSlot` likewise bounds `r1.rewardWindow ≤ reqSlot - entrySlot`;
    3. `minRewardSize` never grows on top-ups when `0 < r.shares` and never exceeds `shares`;
    4. Requesting all `r.shares` freezes `activeShares` to `0`. -/
theorem reward_window_capped (r : ExitReceipt) (mintSh reqSh entrySlot reqSlot : Nat) :
    (∀ r1, (r.onDeposit mintSh entrySlot).onRequestExit reqSh reqSlot = some r1 →
      entrySlot ≤ r1.startSlot ∧
      r1.exitReqSlot = reqSlot ∧
      r1.rewardWindow ≤ reqSlot - entrySlot ∧
      (∀ a b, r1.startSlot ≤ a → a ≤ b → b ≤ r1.exitReqSlot →
        b - a ≤ r1.rewardWindow ∧ b - a ≤ reqSlot - entrySlot)) ∧
    (∀ r1, (r.onCancelExit entrySlot).onRequestExit reqSh reqSlot = some r1 →
      entrySlot ≤ r1.startSlot ∧
      r1.exitReqSlot = reqSlot ∧
      r1.rewardWindow ≤ reqSlot - entrySlot ∧
      (∀ a b, r1.startSlot ≤ a → a ≤ b → b ≤ r1.exitReqSlot →
        b - a ≤ r1.rewardWindow ∧ b - a ≤ reqSlot - entrySlot)) ∧
    (0 < r.shares → (r.onDeposit mintSh entrySlot).minRewardSize ≤ r.minRewardSize) ∧
    (∀ r1, r.onRequestExit r.shares reqSlot = some r1 → r1.activeShares = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r1 hOk
    unfold onRequestExit at hOk
    split at hOk
    · cases hOk
      dsimp only [onDeposit, rewardWindow] at *
      have hStart : entrySlot ≤ max r.startSlot entrySlot := Nat.le_max_right _ _
      refine ⟨hStart, rfl, Nat.sub_le_sub_left hStart reqSlot, fun a b ha hab hb => ?_⟩
      omega
    · cases hOk
  · intro r1 hOk
    unfold onRequestExit at hOk
    split at hOk
    · cases hOk
      dsimp only [onCancelExit, rewardWindow] at *
      have hStart : entrySlot ≤ max r.startSlot entrySlot := Nat.le_max_right _ _
      refine ⟨hStart, rfl, Nat.sub_le_sub_left hStart reqSlot, fun a b ha hab hb => ?_⟩
      omega
    · cases hOk
  · intro hPos
    unfold onDeposit
    have hNe : r.shares ≠ 0 := Nat.ne_of_gt hPos
    simp only [hNe, ↓reduceIte]
    exact Nat.min_le_left _ _
  · intro r1 hOk
    unfold onRequestExit at hOk
    split at hOk
    · cases hOk
      simp [activeShares]
    · cases hOk

/-- Monotonic-slot multi-step receipt trace across all 4 receipt transitions. -/
inductive ReceiptStep (delay : Nat) : Nat → ExitReceipt → ExitReceipt → Prop where
  | deposit (r : ExitReceipt) (mintSh curSlot : Nat) :
      ReceiptStep delay curSlot r (r.onDeposit mintSh curSlot)
  | requestExit (r r' : ExitReceipt) (reqSh curSlot : Nat)
      (hOk : r.onRequestExit reqSh curSlot = some r') :
      ReceiptStep delay curSlot r r'
  | cancelExit (r : ExitReceipt) (curSlot : Nat) :
      ReceiptStep delay curSlot r (r.onCancelExit curSlot)
  | executeExit (r r' : ExitReceipt) (burnSh curSlot : Nat)
      (hOk : r.onExecuteExit delay burnSh curSlot = some r') :
      ReceiptStep delay curSlot r r'

/-- Reflexive-transitive closure of `ReceiptStep`. -/
inductive ReceiptTrace (delay : Nat) : ExitReceipt → ExitReceipt → Prop where
  | refl (r : ExitReceipt) : ReceiptTrace delay r r
  | step {r0 r1 r2 : ExitReceipt} {curSlot : Nat} :
      ReceiptTrace delay r0 r1 →
      ReceiptStep delay curSlot r1 r2 →
      ReceiptTrace delay r0 r2

theorem ReceiptTrace.preserves_inv {delay : Nat} {r0 r1 : ExitReceipt}
    (hInv0 : r0.inv) (hTr : ReceiptTrace delay r0 r1) : r1.inv := by
  induction hTr with
  | refl => exact hInv0
  | step _ hSt ih =>
    cases hSt with
    | deposit _ mintSh _ => exact onDeposit_inv _ mintSh _ ih
    | requestExit _ _ reqSh _ hOk => exact onRequestExit_inv _ _ reqSh _ ih hOk
    | cancelExit _ _ => exact onCancelExit_inv _ _ ih
    | executeExit _ _ burnSh _ hOk => exact onExecuteExit_inv delay _ _ burnSh _ ih hOk

end ExitReceipt

/-! #### 4.1 Delayed-Exit Cap Snapshot & Downside Loss Absorption -/

/-- Request-time payout cap snapshotted when queuing `reqShares`. -/
def snapshotExitCap (cfg : PoolConfig) (reqShares totalShares totalAssets : Nat) : Nat :=
  redeemAssets cfg reqShares totalShares totalAssets

/-- Delayed-exit payout gate: pays `min(liveRedemption, floor(burnSh * exitCap / pendingSh))`,
    capping upside gains accrued after request time while passing downside losses through. -/
def cappedExitPayout (cfg : PoolConfig)
    (burnSh pendingSh exitCap totalShares totalAssets : Nat) : Nat :=
  min (redeemAssets cfg burnSh totalShares totalAssets) (burnSh * exitCap / pendingSh)

theorem cappedExitPayout_le_live (cfg : PoolConfig)
    (burnSh pendingSh exitCap totalShares totalAssets : Nat) :
    cappedExitPayout cfg burnSh pendingSh exitCap totalShares totalAssets ≤
      redeemAssets cfg burnSh totalShares totalAssets :=
  Nat.min_le_left _ _

theorem cappedExitPayout_le_cap (cfg : PoolConfig)
    (burnSh pendingSh exitCap totalShares totalAssets : Nat) :
    cappedExitPayout cfg burnSh pendingSh exitCap totalShares totalAssets ≤
      burnSh * exitCap / pendingSh :=
  Nat.min_le_right _ _

/-- **Downside Loss Absorption During Cooldown (`cappedExitPayout_loss_absorbed`)**:
    If pool assets fall from `A₀` (when `exitCap` was snapshotted) to `A₁ ≤ A₀` during the
    cooldown window, `cappedExitPayout` drops to at most `redeemAssets cfg burnSh S A₁`,
    preventing fixed-price bank runs and preserving remaining shareholders' backing ratio. -/
theorem cappedExitPayout_loss_absorbed (cfg : PoolConfig)
    (burnSh pendingSh exitCap S A₀ A₁ : Nat)
    (hLoss : A₁ ≤ A₀) (hSh : burnSh ≤ S) (hS : 0 < S + cfg.vShares) :
    let pay := cappedExitPayout cfg burnSh pendingSh exitCap S A₁
    pay ≤ redeemAssets cfg burnSh S A₁ ∧
    redeemAssets cfg burnSh S A₁ ≤ redeemAssets cfg burnSh S A₀ ∧
    (A₁ + cfg.vAssets) * (S - burnSh + cfg.vShares) ≤
      (A₁ - pay + cfg.vAssets) * (S + cfg.vShares) :=
  ⟨cappedExitPayout_le_live cfg burnSh pendingSh exitCap S A₁,
   redeemAssets_mono_assets cfg hLoss,
   withdraw_capped_preserves_ratio_ge cfg burnSh S A₁ _ hSh hS
     (cappedExitPayout_le_live cfg burnSh pendingSh exitCap S A₁)⟩

/-! ### 5. Smoke Witnesses & Hygiene v4 Self-Audit -/

private theorem smoke_standard_pool_lifecycle :
    let cfg := PoolConfig.standard
    let s0 : PoolState := ⟨0, 0⟩
    let m1 := mintShares cfg 100 s0.totalShares s0.totalAssets
    let s1 : PoolState := ⟨s0.totalShares + m1, s0.totalAssets + 100⟩
    let s2 : PoolState := ⟨s1.totalShares, s1.totalAssets + 50⟩
    let out := redeemAssets cfg m1 s2.totalShares s2.totalAssets
    m1 = 100 ∧ 100 ≤ out ∧ out ≤ 150 := by
  decide

private theorem smoke_exit_receipt_lifecycle :
    let r0 := ExitReceipt.empty.onDeposit 50 10
    (r0.inv ∧
     ((r0.onRequestExit 30 12).bind (fun r1 => r1.onExecuteExit 5 20 12)) = none) := by
  refine ⟨ExitReceipt.onDeposit_inv _ 50 10 ExitReceipt.empty_inv, by decide⟩

end LeanSVM.Verify.SharePoolMath

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SharePoolMath.")
