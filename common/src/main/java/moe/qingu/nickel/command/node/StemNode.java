/*
 * Copyright 2025 QiguaiAAAA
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
 * 版权所有 2025 QiguaiAAAA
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

package moe.qingu.nickel.command.node;

import moe.qingu.nickel.command.branch.CommandBranch;
import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.neume.Neumes;
import moe.qingu.nickel.reader.InputReader;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

/**
 * @author QiguaiAAAA
 */
public abstract class StemNode<S,B> implements ICommandNode<S,B> {
    protected final @Nullable ICommandNode<? super S,? super B> childNode;

    protected StemNode(final @Nullable ICommandNode<? super S, ? super B> childNode) {
        this.childNode = childNode;
    }

    public final void validateOptionalEffect(){
        if(childNode == null) return;
        if(!(this instanceof IOptionalNode)) return;
        final IOptionalNode<?,?> self = (IOptionalNode<?,?>) this;
        if(self.getOptionalMode() != OptionalMode.OPTIONAL) return;
        if(childNode instanceof IOptionalNode){
            final IOptionalNode<?,?> child = (IOptionalNode<?, ?>) childNode; //这里只能做部分检查，有些复杂情况，例如接 SmartSplitNode 无法检查到
            if(!child.getOptionalMode().isOptional()) throw new IllegalArgumentException("False Optional requires children to be optional!");
        }
    }

    @Nullable
    public final ICommandNode<? super S, ? super B> getChildNode() {
        return childNode;
    }

    public boolean isRouter() {
        return false;
    }

    @Nonnull
    @Override
    public CommandBranch branch() {
        if(childNode == null) return new CommandBranch(Neumes.SKIP);
        return childNode.branch(); //<>可以被忽略
    }

    /**
     * 自身相当于 {@link moe.qingu.nickel.neume.Neumes#SKIP}
     * @param input 当前命令的输入。
     */
    @Nonnull
    @Override
    public ClaimResult claim(@Nonnull final InputReader<? extends S> input) {
        if(this.childNode == null) return ClaimResult.YES;
        return this.childNode.claim(input);
    }
}
