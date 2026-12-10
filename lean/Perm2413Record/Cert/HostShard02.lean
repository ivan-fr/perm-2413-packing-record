import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 53..105 (53 hosts). -/
private theorem h_53 : hostCertOK (hostAt 53) = true := by decide +kernel
private theorem h_54 : hostCertOK (hostAt 54) = true := by decide +kernel
private theorem h_55 : hostCertOK (hostAt 55) = true := by decide +kernel
private theorem h_56 : hostCertOK (hostAt 56) = true := by decide +kernel
private theorem h_57 : hostCertOK (hostAt 57) = true := by decide +kernel
private theorem h_58 : hostCertOK (hostAt 58) = true := by decide +kernel
private theorem h_59 : hostCertOK (hostAt 59) = true := by decide +kernel
private theorem h_60 : hostCertOK (hostAt 60) = true := by decide +kernel
private theorem h_61 : hostCertOK (hostAt 61) = true := by decide +kernel
private theorem h_62 : hostCertOK (hostAt 62) = true := by decide +kernel
private theorem h_63 : hostCertOK (hostAt 63) = true := by decide +kernel
private theorem h_64 : hostCertOK (hostAt 64) = true := by decide +kernel
private theorem h_65 : hostCertOK (hostAt 65) = true := by decide +kernel
private theorem h_66 : hostCertOK (hostAt 66) = true := by decide +kernel
private theorem h_67 : hostCertOK (hostAt 67) = true := by decide +kernel
private theorem h_68 : hostCertOK (hostAt 68) = true := by decide +kernel
private theorem h_69 : hostCertOK (hostAt 69) = true := by decide +kernel
private theorem h_70 : hostCertOK (hostAt 70) = true := by decide +kernel
private theorem h_71 : hostCertOK (hostAt 71) = true := by decide +kernel
private theorem h_72 : hostCertOK (hostAt 72) = true := by decide +kernel
private theorem h_73 : hostCertOK (hostAt 73) = true := by decide +kernel
private theorem h_74 : hostCertOK (hostAt 74) = true := by decide +kernel
private theorem h_75 : hostCertOK (hostAt 75) = true := by decide +kernel
private theorem h_76 : hostCertOK (hostAt 76) = true := by decide +kernel
private theorem h_77 : hostCertOK (hostAt 77) = true := by decide +kernel
private theorem h_78 : hostCertOK (hostAt 78) = true := by decide +kernel
private theorem h_79 : hostCertOK (hostAt 79) = true := by decide +kernel
private theorem h_80 : hostCertOK (hostAt 80) = true := by decide +kernel
private theorem h_81 : hostCertOK (hostAt 81) = true := by decide +kernel
private theorem h_82 : hostCertOK (hostAt 82) = true := by decide +kernel
private theorem h_83 : hostCertOK (hostAt 83) = true := by decide +kernel
private theorem h_84 : hostCertOK (hostAt 84) = true := by decide +kernel
private theorem h_85 : hostCertOK (hostAt 85) = true := by decide +kernel
private theorem h_86 : hostCertOK (hostAt 86) = true := by decide +kernel
private theorem h_87 : hostCertOK (hostAt 87) = true := by decide +kernel
private theorem h_88 : hostCertOK (hostAt 88) = true := by decide +kernel
private theorem h_89 : hostCertOK (hostAt 89) = true := by decide +kernel
private theorem h_90 : hostCertOK (hostAt 90) = true := by decide +kernel
private theorem h_91 : hostCertOK (hostAt 91) = true := by decide +kernel
private theorem h_92 : hostCertOK (hostAt 92) = true := by decide +kernel
private theorem h_93 : hostCertOK (hostAt 93) = true := by decide +kernel
private theorem h_94 : hostCertOK (hostAt 94) = true := by decide +kernel
private theorem h_95 : hostCertOK (hostAt 95) = true := by decide +kernel
private theorem h_96 : hostCertOK (hostAt 96) = true := by decide +kernel
private theorem h_97 : hostCertOK (hostAt 97) = true := by decide +kernel
private theorem h_98 : hostCertOK (hostAt 98) = true := by decide +kernel
private theorem h_99 : hostCertOK (hostAt 99) = true := by decide +kernel
private theorem h_100 : hostCertOK (hostAt 100) = true := by decide +kernel
private theorem h_101 : hostCertOK (hostAt 101) = true := by decide +kernel
private theorem h_102 : hostCertOK (hostAt 102) = true := by decide +kernel
private theorem h_103 : hostCertOK (hostAt 103) = true := by decide +kernel
private theorem h_104 : hostCertOK (hostAt 104) = true := by decide +kernel
private theorem h_105 : hostCertOK (hostAt 105) = true := by decide +kernel

theorem shard02_ok (i : Nat) (hlo : 53 ≤ i) (hhi : i < 106) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 53 < 53 := by omega
  have heq : i = 53 + (i - 53) := by omega
  rw [heq]
  match i - 53, hd with
  | 0, _ => exact h_53
  | 1, _ => exact h_54
  | 2, _ => exact h_55
  | 3, _ => exact h_56
  | 4, _ => exact h_57
  | 5, _ => exact h_58
  | 6, _ => exact h_59
  | 7, _ => exact h_60
  | 8, _ => exact h_61
  | 9, _ => exact h_62
  | 10, _ => exact h_63
  | 11, _ => exact h_64
  | 12, _ => exact h_65
  | 13, _ => exact h_66
  | 14, _ => exact h_67
  | 15, _ => exact h_68
  | 16, _ => exact h_69
  | 17, _ => exact h_70
  | 18, _ => exact h_71
  | 19, _ => exact h_72
  | 20, _ => exact h_73
  | 21, _ => exact h_74
  | 22, _ => exact h_75
  | 23, _ => exact h_76
  | 24, _ => exact h_77
  | 25, _ => exact h_78
  | 26, _ => exact h_79
  | 27, _ => exact h_80
  | 28, _ => exact h_81
  | 29, _ => exact h_82
  | 30, _ => exact h_83
  | 31, _ => exact h_84
  | 32, _ => exact h_85
  | 33, _ => exact h_86
  | 34, _ => exact h_87
  | 35, _ => exact h_88
  | 36, _ => exact h_89
  | 37, _ => exact h_90
  | 38, _ => exact h_91
  | 39, _ => exact h_92
  | 40, _ => exact h_93
  | 41, _ => exact h_94
  | 42, _ => exact h_95
  | 43, _ => exact h_96
  | 44, _ => exact h_97
  | 45, _ => exact h_98
  | 46, _ => exact h_99
  | 47, _ => exact h_100
  | 48, _ => exact h_101
  | 49, _ => exact h_102
  | 50, _ => exact h_103
  | 51, _ => exact h_104
  | 52, _ => exact h_105
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
