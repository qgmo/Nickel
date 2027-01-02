/*
 * Copyright 2027 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2027 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.neume.mode;

import javax.annotation.Nonnull;

/**
 * 调式
 * 尽量保持本调
 * @author QGMoe
 */
public enum NeumeMode {
    ORDINARY (false, false ,false),  // 普通，没什么特别的
    SKIPPABLE(true , true  ,false){  // 可跳过

        @Nonnull
        @Override
        public NeumeMode withoutSkippable() {
            return CATCH_ALL;
        }
    },
    CATCH_ALL(false, true  ,false),  // 兜底
    TERMINAL (false, false ,true ){  // 终止

        @Nonnull
        @Override
        public NeumeMode withoutTerminal() {
            return ORDINARY;
        }
    },
    CLOSING  (false, true  ,true ){  // 收尾

        @Nonnull
        @Override
        public NeumeMode withoutTerminal() {
            return CATCH_ALL;
        }
    };

    private final byte mode;

    NeumeMode(final boolean skippable, final boolean catchAll, final boolean terminal) {
        this.mode = (byte) ((skippable? 1 : 0) | (catchAll? 0b10 : 0) | (terminal? 0b100 : 0));
    }

    public final boolean isSkippable(){
        return (mode & 1) != 0;
    }

    public final boolean isCatchAll(){
        return (mode & 0b10) != 0;
    }

    public final boolean isTerminal(){
        return (mode & 0b100) != 0;
    }

    @Nonnull
    public NeumeMode withoutSkippable(){
        return this;
    }

    @Nonnull
    public NeumeMode withoutTerminal(){
        return this;
    }

    @Nonnull
    public final NeumeMode then(final @Nonnull NeumeMode r){
        switch (this){
            case SKIPPABLE: return r;
            case ORDINARY: if(r.isTerminal()) return TERMINAL;
            case CATCH_ALL: if(r.isTerminal()) return CLOSING;
            default: return this;
        }
    }

    @Nonnull
    public final NeumeMode or(final @Nonnull NeumeMode r){
        switch (this){
            case ORDINARY: return r.withoutTerminal();
            case TERMINAL: return r;
            default: return this;
        }
    }
}
