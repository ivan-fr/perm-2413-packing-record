import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 0..52 (53 hosts). -/
private theorem h_0 : hostCertOK (hostAt 0) = true := by decide +kernel
private theorem h_1 : hostCertOK (hostAt 1) = true := by decide +kernel
private theorem h_2 : hostCertOK (hostAt 2) = true := by decide +kernel
private theorem h_3 : hostCertOK (hostAt 3) = true := by decide +kernel
private theorem h_4 : hostCertOK (hostAt 4) = true := by decide +kernel
private theorem h_5 : hostCertOK (hostAt 5) = true := by decide +kernel
private theorem h_6 : hostCertOK (hostAt 6) = true := by decide +kernel
private theorem h_7 : hostCertOK (hostAt 7) = true := by decide +kernel
private theorem h_8 : hostCertOK (hostAt 8) = true := by decide +kernel
private theorem h_9 : hostCertOK (hostAt 9) = true := by decide +kernel
private theorem h_10 : hostCertOK (hostAt 10) = true := by decide +kernel
private theorem h_11 : hostCertOK (hostAt 11) = true := by decide +kernel
private theorem h_12 : hostCertOK (hostAt 12) = true := by decide +kernel
private theorem h_13 : hostCertOK (hostAt 13) = true := by decide +kernel
private theorem h_14 : hostCertOK (hostAt 14) = true := by decide +kernel
private theorem h_15 : hostCertOK (hostAt 15) = true := by decide +kernel
private theorem h_16 : hostCertOK (hostAt 16) = true := by decide +kernel
private theorem h_17 : hostCertOK (hostAt 17) = true := by decide +kernel
private theorem h_18 : hostCertOK (hostAt 18) = true := by decide +kernel
private theorem h_19 : hostCertOK (hostAt 19) = true := by decide +kernel
private theorem h_20 : hostCertOK (hostAt 20) = true := by decide +kernel
private theorem h_21 : hostCertOK (hostAt 21) = true := by decide +kernel
private theorem h_22 : hostCertOK (hostAt 22) = true := by decide +kernel
private theorem h_23 : hostCertOK (hostAt 23) = true := by decide +kernel
private theorem h_24 : hostCertOK (hostAt 24) = true := by decide +kernel
private theorem h_25 : hostCertOK (hostAt 25) = true := by decide +kernel
private theorem h_26 : hostCertOK (hostAt 26) = true := by decide +kernel
private theorem h_27 : hostCertOK (hostAt 27) = true := by decide +kernel
private theorem h_28 : hostCertOK (hostAt 28) = true := by decide +kernel
private theorem h_29 : hostCertOK (hostAt 29) = true := by decide +kernel
private theorem h_30 : hostCertOK (hostAt 30) = true := by decide +kernel
private theorem h_31 : hostCertOK (hostAt 31) = true := by decide +kernel
private theorem h_32 : hostCertOK (hostAt 32) = true := by decide +kernel
private theorem h_33 : hostCertOK (hostAt 33) = true := by decide +kernel
private theorem h_34 : hostCertOK (hostAt 34) = true := by decide +kernel
private theorem h_35 : hostCertOK (hostAt 35) = true := by decide +kernel
private theorem h_36 : hostCertOK (hostAt 36) = true := by decide +kernel
private theorem h_37 : hostCertOK (hostAt 37) = true := by decide +kernel
private theorem h_38 : hostCertOK (hostAt 38) = true := by decide +kernel
private theorem h_39 : hostCertOK (hostAt 39) = true := by decide +kernel
private theorem h_40 : hostCertOK (hostAt 40) = true := by decide +kernel
private theorem h_41 : hostCertOK (hostAt 41) = true := by decide +kernel
private theorem h_42 : hostCertOK (hostAt 42) = true := by decide +kernel
private theorem h_43 : hostCertOK (hostAt 43) = true := by decide +kernel
private theorem h_44 : hostCertOK (hostAt 44) = true := by decide +kernel
private theorem h_45 : hostCertOK (hostAt 45) = true := by decide +kernel
private theorem h_46 : hostCertOK (hostAt 46) = true := by decide +kernel
private theorem h_47 : hostCertOK (hostAt 47) = true := by decide +kernel
private theorem h_48 : hostCertOK (hostAt 48) = true := by decide +kernel
private theorem h_49 : hostCertOK (hostAt 49) = true := by decide +kernel
private theorem h_50 : hostCertOK (hostAt 50) = true := by decide +kernel
private theorem h_51 : hostCertOK (hostAt 51) = true := by decide +kernel
private theorem h_52 : hostCertOK (hostAt 52) = true := by decide +kernel

theorem shard01_ok (i : Nat) (hlo : 0 ≤ i) (hhi : i < 53) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 0 < 53 := by omega
  have heq : i = 0 + (i - 0) := by omega
  rw [heq]
  match i - 0, hd with
  | 0, _ => exact h_0
  | 1, _ => exact h_1
  | 2, _ => exact h_2
  | 3, _ => exact h_3
  | 4, _ => exact h_4
  | 5, _ => exact h_5
  | 6, _ => exact h_6
  | 7, _ => exact h_7
  | 8, _ => exact h_8
  | 9, _ => exact h_9
  | 10, _ => exact h_10
  | 11, _ => exact h_11
  | 12, _ => exact h_12
  | 13, _ => exact h_13
  | 14, _ => exact h_14
  | 15, _ => exact h_15
  | 16, _ => exact h_16
  | 17, _ => exact h_17
  | 18, _ => exact h_18
  | 19, _ => exact h_19
  | 20, _ => exact h_20
  | 21, _ => exact h_21
  | 22, _ => exact h_22
  | 23, _ => exact h_23
  | 24, _ => exact h_24
  | 25, _ => exact h_25
  | 26, _ => exact h_26
  | 27, _ => exact h_27
  | 28, _ => exact h_28
  | 29, _ => exact h_29
  | 30, _ => exact h_30
  | 31, _ => exact h_31
  | 32, _ => exact h_32
  | 33, _ => exact h_33
  | 34, _ => exact h_34
  | 35, _ => exact h_35
  | 36, _ => exact h_36
  | 37, _ => exact h_37
  | 38, _ => exact h_38
  | 39, _ => exact h_39
  | 40, _ => exact h_40
  | 41, _ => exact h_41
  | 42, _ => exact h_42
  | 43, _ => exact h_43
  | 44, _ => exact h_44
  | 45, _ => exact h_45
  | 46, _ => exact h_46
  | 47, _ => exact h_47
  | 48, _ => exact h_48
  | 49, _ => exact h_49
  | 50, _ => exact h_50
  | 51, _ => exact h_51
  | 52, _ => exact h_52
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
