import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 1166..1218 (53 hosts). -/
private theorem h_1166 : hostCertOK (hostAt 1166) = true := by decide +kernel
private theorem h_1167 : hostCertOK (hostAt 1167) = true := by decide +kernel
private theorem h_1168 : hostCertOK (hostAt 1168) = true := by decide +kernel
private theorem h_1169 : hostCertOK (hostAt 1169) = true := by decide +kernel
private theorem h_1170 : hostCertOK (hostAt 1170) = true := by decide +kernel
private theorem h_1171 : hostCertOK (hostAt 1171) = true := by decide +kernel
private theorem h_1172 : hostCertOK (hostAt 1172) = true := by decide +kernel
private theorem h_1173 : hostCertOK (hostAt 1173) = true := by decide +kernel
private theorem h_1174 : hostCertOK (hostAt 1174) = true := by decide +kernel
private theorem h_1175 : hostCertOK (hostAt 1175) = true := by decide +kernel
private theorem h_1176 : hostCertOK (hostAt 1176) = true := by decide +kernel
private theorem h_1177 : hostCertOK (hostAt 1177) = true := by decide +kernel
private theorem h_1178 : hostCertOK (hostAt 1178) = true := by decide +kernel
private theorem h_1179 : hostCertOK (hostAt 1179) = true := by decide +kernel
private theorem h_1180 : hostCertOK (hostAt 1180) = true := by decide +kernel
private theorem h_1181 : hostCertOK (hostAt 1181) = true := by decide +kernel
private theorem h_1182 : hostCertOK (hostAt 1182) = true := by decide +kernel
private theorem h_1183 : hostCertOK (hostAt 1183) = true := by decide +kernel
private theorem h_1184 : hostCertOK (hostAt 1184) = true := by decide +kernel
private theorem h_1185 : hostCertOK (hostAt 1185) = true := by decide +kernel
private theorem h_1186 : hostCertOK (hostAt 1186) = true := by decide +kernel
private theorem h_1187 : hostCertOK (hostAt 1187) = true := by decide +kernel
private theorem h_1188 : hostCertOK (hostAt 1188) = true := by decide +kernel
private theorem h_1189 : hostCertOK (hostAt 1189) = true := by decide +kernel
private theorem h_1190 : hostCertOK (hostAt 1190) = true := by decide +kernel
private theorem h_1191 : hostCertOK (hostAt 1191) = true := by decide +kernel
private theorem h_1192 : hostCertOK (hostAt 1192) = true := by decide +kernel
private theorem h_1193 : hostCertOK (hostAt 1193) = true := by decide +kernel
private theorem h_1194 : hostCertOK (hostAt 1194) = true := by decide +kernel
private theorem h_1195 : hostCertOK (hostAt 1195) = true := by decide +kernel
private theorem h_1196 : hostCertOK (hostAt 1196) = true := by decide +kernel
private theorem h_1197 : hostCertOK (hostAt 1197) = true := by decide +kernel
private theorem h_1198 : hostCertOK (hostAt 1198) = true := by decide +kernel
private theorem h_1199 : hostCertOK (hostAt 1199) = true := by decide +kernel
private theorem h_1200 : hostCertOK (hostAt 1200) = true := by decide +kernel
private theorem h_1201 : hostCertOK (hostAt 1201) = true := by decide +kernel
private theorem h_1202 : hostCertOK (hostAt 1202) = true := by decide +kernel
private theorem h_1203 : hostCertOK (hostAt 1203) = true := by decide +kernel
private theorem h_1204 : hostCertOK (hostAt 1204) = true := by decide +kernel
private theorem h_1205 : hostCertOK (hostAt 1205) = true := by decide +kernel
private theorem h_1206 : hostCertOK (hostAt 1206) = true := by decide +kernel
private theorem h_1207 : hostCertOK (hostAt 1207) = true := by decide +kernel
private theorem h_1208 : hostCertOK (hostAt 1208) = true := by decide +kernel
private theorem h_1209 : hostCertOK (hostAt 1209) = true := by decide +kernel
private theorem h_1210 : hostCertOK (hostAt 1210) = true := by decide +kernel
private theorem h_1211 : hostCertOK (hostAt 1211) = true := by decide +kernel
private theorem h_1212 : hostCertOK (hostAt 1212) = true := by decide +kernel
private theorem h_1213 : hostCertOK (hostAt 1213) = true := by decide +kernel
private theorem h_1214 : hostCertOK (hostAt 1214) = true := by decide +kernel
private theorem h_1215 : hostCertOK (hostAt 1215) = true := by decide +kernel
private theorem h_1216 : hostCertOK (hostAt 1216) = true := by decide +kernel
private theorem h_1217 : hostCertOK (hostAt 1217) = true := by decide +kernel
private theorem h_1218 : hostCertOK (hostAt 1218) = true := by decide +kernel

theorem shard23_ok (i : Nat) (hlo : 1166 ≤ i) (hhi : i < 1219) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 1166 < 53 := by omega
  have heq : i = 1166 + (i - 1166) := by omega
  rw [heq]
  match i - 1166, hd with
  | 0, _ => exact h_1166
  | 1, _ => exact h_1167
  | 2, _ => exact h_1168
  | 3, _ => exact h_1169
  | 4, _ => exact h_1170
  | 5, _ => exact h_1171
  | 6, _ => exact h_1172
  | 7, _ => exact h_1173
  | 8, _ => exact h_1174
  | 9, _ => exact h_1175
  | 10, _ => exact h_1176
  | 11, _ => exact h_1177
  | 12, _ => exact h_1178
  | 13, _ => exact h_1179
  | 14, _ => exact h_1180
  | 15, _ => exact h_1181
  | 16, _ => exact h_1182
  | 17, _ => exact h_1183
  | 18, _ => exact h_1184
  | 19, _ => exact h_1185
  | 20, _ => exact h_1186
  | 21, _ => exact h_1187
  | 22, _ => exact h_1188
  | 23, _ => exact h_1189
  | 24, _ => exact h_1190
  | 25, _ => exact h_1191
  | 26, _ => exact h_1192
  | 27, _ => exact h_1193
  | 28, _ => exact h_1194
  | 29, _ => exact h_1195
  | 30, _ => exact h_1196
  | 31, _ => exact h_1197
  | 32, _ => exact h_1198
  | 33, _ => exact h_1199
  | 34, _ => exact h_1200
  | 35, _ => exact h_1201
  | 36, _ => exact h_1202
  | 37, _ => exact h_1203
  | 38, _ => exact h_1204
  | 39, _ => exact h_1205
  | 40, _ => exact h_1206
  | 41, _ => exact h_1207
  | 42, _ => exact h_1208
  | 43, _ => exact h_1209
  | 44, _ => exact h_1210
  | 45, _ => exact h_1211
  | 46, _ => exact h_1212
  | 47, _ => exact h_1213
  | 48, _ => exact h_1214
  | 49, _ => exact h_1215
  | 50, _ => exact h_1216
  | 51, _ => exact h_1217
  | 52, _ => exact h_1218
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
