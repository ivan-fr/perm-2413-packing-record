import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 1060..1112 (53 hosts). -/
private theorem h_1060 : hostCertOK (hostAt 1060) = true := by decide +kernel
private theorem h_1061 : hostCertOK (hostAt 1061) = true := by decide +kernel
private theorem h_1062 : hostCertOK (hostAt 1062) = true := by decide +kernel
private theorem h_1063 : hostCertOK (hostAt 1063) = true := by decide +kernel
private theorem h_1064 : hostCertOK (hostAt 1064) = true := by decide +kernel
private theorem h_1065 : hostCertOK (hostAt 1065) = true := by decide +kernel
private theorem h_1066 : hostCertOK (hostAt 1066) = true := by decide +kernel
private theorem h_1067 : hostCertOK (hostAt 1067) = true := by decide +kernel
private theorem h_1068 : hostCertOK (hostAt 1068) = true := by decide +kernel
private theorem h_1069 : hostCertOK (hostAt 1069) = true := by decide +kernel
private theorem h_1070 : hostCertOK (hostAt 1070) = true := by decide +kernel
private theorem h_1071 : hostCertOK (hostAt 1071) = true := by decide +kernel
private theorem h_1072 : hostCertOK (hostAt 1072) = true := by decide +kernel
private theorem h_1073 : hostCertOK (hostAt 1073) = true := by decide +kernel
private theorem h_1074 : hostCertOK (hostAt 1074) = true := by decide +kernel
private theorem h_1075 : hostCertOK (hostAt 1075) = true := by decide +kernel
private theorem h_1076 : hostCertOK (hostAt 1076) = true := by decide +kernel
private theorem h_1077 : hostCertOK (hostAt 1077) = true := by decide +kernel
private theorem h_1078 : hostCertOK (hostAt 1078) = true := by decide +kernel
private theorem h_1079 : hostCertOK (hostAt 1079) = true := by decide +kernel
private theorem h_1080 : hostCertOK (hostAt 1080) = true := by decide +kernel
private theorem h_1081 : hostCertOK (hostAt 1081) = true := by decide +kernel
private theorem h_1082 : hostCertOK (hostAt 1082) = true := by decide +kernel
private theorem h_1083 : hostCertOK (hostAt 1083) = true := by decide +kernel
private theorem h_1084 : hostCertOK (hostAt 1084) = true := by decide +kernel
private theorem h_1085 : hostCertOK (hostAt 1085) = true := by decide +kernel
private theorem h_1086 : hostCertOK (hostAt 1086) = true := by decide +kernel
private theorem h_1087 : hostCertOK (hostAt 1087) = true := by decide +kernel
private theorem h_1088 : hostCertOK (hostAt 1088) = true := by decide +kernel
private theorem h_1089 : hostCertOK (hostAt 1089) = true := by decide +kernel
private theorem h_1090 : hostCertOK (hostAt 1090) = true := by decide +kernel
private theorem h_1091 : hostCertOK (hostAt 1091) = true := by decide +kernel
private theorem h_1092 : hostCertOK (hostAt 1092) = true := by decide +kernel
private theorem h_1093 : hostCertOK (hostAt 1093) = true := by decide +kernel
private theorem h_1094 : hostCertOK (hostAt 1094) = true := by decide +kernel
private theorem h_1095 : hostCertOK (hostAt 1095) = true := by decide +kernel
private theorem h_1096 : hostCertOK (hostAt 1096) = true := by decide +kernel
private theorem h_1097 : hostCertOK (hostAt 1097) = true := by decide +kernel
private theorem h_1098 : hostCertOK (hostAt 1098) = true := by decide +kernel
private theorem h_1099 : hostCertOK (hostAt 1099) = true := by decide +kernel
private theorem h_1100 : hostCertOK (hostAt 1100) = true := by decide +kernel
private theorem h_1101 : hostCertOK (hostAt 1101) = true := by decide +kernel
private theorem h_1102 : hostCertOK (hostAt 1102) = true := by decide +kernel
private theorem h_1103 : hostCertOK (hostAt 1103) = true := by decide +kernel
private theorem h_1104 : hostCertOK (hostAt 1104) = true := by decide +kernel
private theorem h_1105 : hostCertOK (hostAt 1105) = true := by decide +kernel
private theorem h_1106 : hostCertOK (hostAt 1106) = true := by decide +kernel
private theorem h_1107 : hostCertOK (hostAt 1107) = true := by decide +kernel
private theorem h_1108 : hostCertOK (hostAt 1108) = true := by decide +kernel
private theorem h_1109 : hostCertOK (hostAt 1109) = true := by decide +kernel
private theorem h_1110 : hostCertOK (hostAt 1110) = true := by decide +kernel
private theorem h_1111 : hostCertOK (hostAt 1111) = true := by decide +kernel
private theorem h_1112 : hostCertOK (hostAt 1112) = true := by decide +kernel

theorem shard21_ok (i : Nat) (hlo : 1060 ≤ i) (hhi : i < 1113) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 1060 < 53 := by omega
  have heq : i = 1060 + (i - 1060) := by omega
  rw [heq]
  match i - 1060, hd with
  | 0, _ => exact h_1060
  | 1, _ => exact h_1061
  | 2, _ => exact h_1062
  | 3, _ => exact h_1063
  | 4, _ => exact h_1064
  | 5, _ => exact h_1065
  | 6, _ => exact h_1066
  | 7, _ => exact h_1067
  | 8, _ => exact h_1068
  | 9, _ => exact h_1069
  | 10, _ => exact h_1070
  | 11, _ => exact h_1071
  | 12, _ => exact h_1072
  | 13, _ => exact h_1073
  | 14, _ => exact h_1074
  | 15, _ => exact h_1075
  | 16, _ => exact h_1076
  | 17, _ => exact h_1077
  | 18, _ => exact h_1078
  | 19, _ => exact h_1079
  | 20, _ => exact h_1080
  | 21, _ => exact h_1081
  | 22, _ => exact h_1082
  | 23, _ => exact h_1083
  | 24, _ => exact h_1084
  | 25, _ => exact h_1085
  | 26, _ => exact h_1086
  | 27, _ => exact h_1087
  | 28, _ => exact h_1088
  | 29, _ => exact h_1089
  | 30, _ => exact h_1090
  | 31, _ => exact h_1091
  | 32, _ => exact h_1092
  | 33, _ => exact h_1093
  | 34, _ => exact h_1094
  | 35, _ => exact h_1095
  | 36, _ => exact h_1096
  | 37, _ => exact h_1097
  | 38, _ => exact h_1098
  | 39, _ => exact h_1099
  | 40, _ => exact h_1100
  | 41, _ => exact h_1101
  | 42, _ => exact h_1102
  | 43, _ => exact h_1103
  | 44, _ => exact h_1104
  | 45, _ => exact h_1105
  | 46, _ => exact h_1106
  | 47, _ => exact h_1107
  | 48, _ => exact h_1108
  | 49, _ => exact h_1109
  | 50, _ => exact h_1110
  | 51, _ => exact h_1111
  | 52, _ => exact h_1112
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
