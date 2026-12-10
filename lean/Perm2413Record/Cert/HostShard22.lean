import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 1113..1165 (53 hosts). -/
private theorem h_1113 : hostCertOK (hostAt 1113) = true := by decide +kernel
private theorem h_1114 : hostCertOK (hostAt 1114) = true := by decide +kernel
private theorem h_1115 : hostCertOK (hostAt 1115) = true := by decide +kernel
private theorem h_1116 : hostCertOK (hostAt 1116) = true := by decide +kernel
private theorem h_1117 : hostCertOK (hostAt 1117) = true := by decide +kernel
private theorem h_1118 : hostCertOK (hostAt 1118) = true := by decide +kernel
private theorem h_1119 : hostCertOK (hostAt 1119) = true := by decide +kernel
private theorem h_1120 : hostCertOK (hostAt 1120) = true := by decide +kernel
private theorem h_1121 : hostCertOK (hostAt 1121) = true := by decide +kernel
private theorem h_1122 : hostCertOK (hostAt 1122) = true := by decide +kernel
private theorem h_1123 : hostCertOK (hostAt 1123) = true := by decide +kernel
private theorem h_1124 : hostCertOK (hostAt 1124) = true := by decide +kernel
private theorem h_1125 : hostCertOK (hostAt 1125) = true := by decide +kernel
private theorem h_1126 : hostCertOK (hostAt 1126) = true := by decide +kernel
private theorem h_1127 : hostCertOK (hostAt 1127) = true := by decide +kernel
private theorem h_1128 : hostCertOK (hostAt 1128) = true := by decide +kernel
private theorem h_1129 : hostCertOK (hostAt 1129) = true := by decide +kernel
private theorem h_1130 : hostCertOK (hostAt 1130) = true := by decide +kernel
private theorem h_1131 : hostCertOK (hostAt 1131) = true := by decide +kernel
private theorem h_1132 : hostCertOK (hostAt 1132) = true := by decide +kernel
private theorem h_1133 : hostCertOK (hostAt 1133) = true := by decide +kernel
private theorem h_1134 : hostCertOK (hostAt 1134) = true := by decide +kernel
private theorem h_1135 : hostCertOK (hostAt 1135) = true := by decide +kernel
private theorem h_1136 : hostCertOK (hostAt 1136) = true := by decide +kernel
private theorem h_1137 : hostCertOK (hostAt 1137) = true := by decide +kernel
private theorem h_1138 : hostCertOK (hostAt 1138) = true := by decide +kernel
private theorem h_1139 : hostCertOK (hostAt 1139) = true := by decide +kernel
private theorem h_1140 : hostCertOK (hostAt 1140) = true := by decide +kernel
private theorem h_1141 : hostCertOK (hostAt 1141) = true := by decide +kernel
private theorem h_1142 : hostCertOK (hostAt 1142) = true := by decide +kernel
private theorem h_1143 : hostCertOK (hostAt 1143) = true := by decide +kernel
private theorem h_1144 : hostCertOK (hostAt 1144) = true := by decide +kernel
private theorem h_1145 : hostCertOK (hostAt 1145) = true := by decide +kernel
private theorem h_1146 : hostCertOK (hostAt 1146) = true := by decide +kernel
private theorem h_1147 : hostCertOK (hostAt 1147) = true := by decide +kernel
private theorem h_1148 : hostCertOK (hostAt 1148) = true := by decide +kernel
private theorem h_1149 : hostCertOK (hostAt 1149) = true := by decide +kernel
private theorem h_1150 : hostCertOK (hostAt 1150) = true := by decide +kernel
private theorem h_1151 : hostCertOK (hostAt 1151) = true := by decide +kernel
private theorem h_1152 : hostCertOK (hostAt 1152) = true := by decide +kernel
private theorem h_1153 : hostCertOK (hostAt 1153) = true := by decide +kernel
private theorem h_1154 : hostCertOK (hostAt 1154) = true := by decide +kernel
private theorem h_1155 : hostCertOK (hostAt 1155) = true := by decide +kernel
private theorem h_1156 : hostCertOK (hostAt 1156) = true := by decide +kernel
private theorem h_1157 : hostCertOK (hostAt 1157) = true := by decide +kernel
private theorem h_1158 : hostCertOK (hostAt 1158) = true := by decide +kernel
private theorem h_1159 : hostCertOK (hostAt 1159) = true := by decide +kernel
private theorem h_1160 : hostCertOK (hostAt 1160) = true := by decide +kernel
private theorem h_1161 : hostCertOK (hostAt 1161) = true := by decide +kernel
private theorem h_1162 : hostCertOK (hostAt 1162) = true := by decide +kernel
private theorem h_1163 : hostCertOK (hostAt 1163) = true := by decide +kernel
private theorem h_1164 : hostCertOK (hostAt 1164) = true := by decide +kernel
private theorem h_1165 : hostCertOK (hostAt 1165) = true := by decide +kernel

theorem shard22_ok (i : Nat) (hlo : 1113 ≤ i) (hhi : i < 1166) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 1113 < 53 := by omega
  have heq : i = 1113 + (i - 1113) := by omega
  rw [heq]
  match i - 1113, hd with
  | 0, _ => exact h_1113
  | 1, _ => exact h_1114
  | 2, _ => exact h_1115
  | 3, _ => exact h_1116
  | 4, _ => exact h_1117
  | 5, _ => exact h_1118
  | 6, _ => exact h_1119
  | 7, _ => exact h_1120
  | 8, _ => exact h_1121
  | 9, _ => exact h_1122
  | 10, _ => exact h_1123
  | 11, _ => exact h_1124
  | 12, _ => exact h_1125
  | 13, _ => exact h_1126
  | 14, _ => exact h_1127
  | 15, _ => exact h_1128
  | 16, _ => exact h_1129
  | 17, _ => exact h_1130
  | 18, _ => exact h_1131
  | 19, _ => exact h_1132
  | 20, _ => exact h_1133
  | 21, _ => exact h_1134
  | 22, _ => exact h_1135
  | 23, _ => exact h_1136
  | 24, _ => exact h_1137
  | 25, _ => exact h_1138
  | 26, _ => exact h_1139
  | 27, _ => exact h_1140
  | 28, _ => exact h_1141
  | 29, _ => exact h_1142
  | 30, _ => exact h_1143
  | 31, _ => exact h_1144
  | 32, _ => exact h_1145
  | 33, _ => exact h_1146
  | 34, _ => exact h_1147
  | 35, _ => exact h_1148
  | 36, _ => exact h_1149
  | 37, _ => exact h_1150
  | 38, _ => exact h_1151
  | 39, _ => exact h_1152
  | 40, _ => exact h_1153
  | 41, _ => exact h_1154
  | 42, _ => exact h_1155
  | 43, _ => exact h_1156
  | 44, _ => exact h_1157
  | 45, _ => exact h_1158
  | 46, _ => exact h_1159
  | 47, _ => exact h_1160
  | 48, _ => exact h_1161
  | 49, _ => exact h_1162
  | 50, _ => exact h_1163
  | 51, _ => exact h_1164
  | 52, _ => exact h_1165
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
